// Independent finite check for the cutoff derived in C2/P626.
// A translation before cutting the circle only changes which mark comes first.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
int main() {
    std::array<int,29> src, residues, marks;
    for (int &x : src) if (!(std::cin >> x)) return 1;
    int target = 622;
    long long total = 0, distinct = 0, windows = 0, legal = 0;
    for (int m = 29; m <= 3*target; ++m) {
        for (int a = 0; a < m; ++a) {
            ++total;
            for (int i = 0; i < 29; ++i) residues[i] = (a * src[i]) % m;
            std::sort(residues.begin(), residues.end());
            if (std::adjacent_find(residues.begin(), residues.end()) != residues.end()) continue;
            ++distinct;
            for (int k = 0; k < 29; ++k) {
                int previous = (k+28)%29;
                int gap = (residues[k] - residues[previous] + m) % m;
                if (m - gap > target) continue;
                ++windows;
                for (int i = 0; i < 29; ++i)
                    marks[i] = (residues[(k+i)%29] - residues[k] + m) % m;
                std::array<bool,623> used{};
                bool ok = true;
                for (int j = 1; j < 29 && ok; ++j)
                    for (int i = 0; i < j; ++i) {
                        int d = marks[j]-marks[i];
                        if (used[d]) { ok = false; break; }
                        used[d] = true;
                    }
                if (ok) { ++legal; std::cerr << m << " " << a << " " << k << "\n"; }
            }
        }
    }
    std::cout << total << " " << distinct << " " << windows << " " << legal << "\n";
}
