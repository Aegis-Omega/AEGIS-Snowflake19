// Independent unquotiented scan of ternary projective supports through 25.
// C++20, standard library. The highest nonzero coefficient is fixed to +1.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>

using Mask = std::uint64_t;
struct Word { Mask pos, neg; };
std::array<Word,19> col{};
std::uint64_t count = 0;

void scan(int i, Word v) {
    if (i < 0) {
        ++count;
        Mask support = v.pos | v.neg;
        int w = std::popcount(support);
        if (w <= 25)
            std::printf("%d %016llx\n",w,static_cast<unsigned long long>(support));
        return;
    }
    // Adding a character rotates the three indicator planes in opposite
    // directions on its two halves. The other branch adds its negative.
    Mask z = ~(v.pos | v.neg), p = col[i].pos, n = col[i].neg;
    scan(i-1, v);
    scan(i-1, {(z&p)|(v.neg&n), (v.pos&p)|(z&n)});
    scan(i-1, {(z&n)|(v.neg&p), (v.pos&n)|(z&p)});
}

int main() {
    for (int x=0; x<19; ++x) {
        int t=x, e=0;
        for (int j=0;j<6;++j) {
            if (5<=t && t<=9) e |= 1<<j;
            t=(8*t)%19;
        }
        Mask p=0;
        for (unsigned s=0; s<64; ++s)
            if (std::popcount(s & static_cast<unsigned>(e))%2==0) p |= Mask(1)<<s;
        col[x] = {p,~p};
        scan(x-1,col[x]);
    }
    std::fprintf(stderr,"Direct enumeration visited %llu projective words\n",
                 static_cast<unsigned long long>(count));
    return count == 581130733 && !std::ferror(stdout) ? 0 : 1;
}
