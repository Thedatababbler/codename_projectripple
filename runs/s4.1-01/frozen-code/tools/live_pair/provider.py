"""The two arms use the same stateless provider adapter and separate message histories."""
import os
from decimal import Decimal

from genai_prices import calc_price
from genai_prices.types import Usage
from pydantic_ai.models import ModelRequestParameters


KEYS = {"openai": "OPENAI_API_KEY", "anthropic": "ANTHROPIC_API_KEY"}


def configuration():
    setting = os.getenv("RIPPLE_MODEL_B", "").strip()
    if not setting:
        return None, ["RIPPLE_MODEL_B (openai:<model-id> or anthropic:<model-id>)",
                      *([] if any(os.getenv(k) for k in KEYS.values()) else
                        ["OPENAI_API_KEY or ANTHROPIC_API_KEY for the selected provider"])]
    family, _, name = setting.partition(":")
    if family not in KEYS or not name:
        return None, ["RIPPLE_MODEL_B must specify openai:<model-id> or anthropic:<model-id>"]
    return (family, name), ([] if os.getenv(KEYS[family]) else [KEYS[family]])


class Receiver:
    def __init__(self, family, name, *, messages_proxy=False):
        self.family, self.name = family, name
        if messages_proxy and (family != "openai" or not os.getenv("OPENAI_BASE_URL")):
            raise ValueError("The Messages proxy requires an explicit OpenAI-compatible base URL")
        if family == "openai" and not messages_proxy:
            from openai import AsyncOpenAI
            from pydantic_ai.models.openai import OpenAIResponsesModel
            from pydantic_ai.providers.openai import OpenAIProvider
            self.client = AsyncOpenAI(api_key=os.environ[KEYS[family]], base_url=os.getenv("OPENAI_BASE_URL"),
                                      max_retries=0, timeout=90)
            self.model = OpenAIResponsesModel(name, provider=OpenAIProvider(openai_client=self.client))
            self.settings = {"openai_store": False}
        else:
            from anthropic import AsyncAnthropic
            from pydantic_ai.models.anthropic import AnthropicModel
            from pydantic_ai.providers.anthropic import AnthropicProvider
            url = (os.environ["OPENAI_BASE_URL"].rstrip("/").removesuffix("/v1")
                   if messages_proxy else os.getenv("ANTHROPIC_BASE_URL"))
            self.client = AsyncAnthropic(api_key=os.environ[KEYS[family]], base_url=url,
                                         max_retries=0, timeout=90)
            self.model = AnthropicModel(name, provider=AnthropicProvider(anthropic_client=self.client))
            self.settings = {}
        self.params = ModelRequestParameters()

    def price(self, usage):
        return Decimal(calc_price(usage, self.name, provider_id=self.family).total_price)

    def reserve_price(self, inputs, outputs):
        return self.price(Usage(input_tokens=inputs, output_tokens=outputs))

    async def count(self, history):
        result = await self.model.count_tokens(history, self.settings, self.params)
        return result.input_tokens

    async def respond(self, history, max_tokens):
        return await self.model.request(history, {**self.settings, "max_tokens": max_tokens}, self.params)
