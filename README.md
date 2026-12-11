# Assignment

[![License BSD3](https://img.shields.io/badge/license-BSD3-brightgreen.svg)](https://opensource.org/licenses/BSD-3-Clause)
[![Hackage](https://img.shields.io/hackage/v/assignment.svg?style=flat)](https://hackage.haskell.org/package/assignment)
[![Stackage Nightly](https://www.stackage.org/package/assignment/badge/nightly)](https://www.stackage.org/nightly/package/assignment)
[![Stackage LTS](https://www.stackage.org/package/assignment/badge/lts)](https://www.stackage.org/lts/package/assignment)

This package implements a solution to the [assignment problem][problem]. It
follows the variant of the so-called [Hungarian algorithm][hungarian] that
finds shortest augmenting paths while maintaining dual potentials and works
in *O(m^2 n)*, where *m* and *n* are the sizes of the smaller and the larger
collection.

[problem]: https://en.wikipedia.org/wiki/Assignment_problem
[hungarian]: https://en.wikipedia.org/wiki/Hungarian_algorithm

## Contribution

Issues, bugs, and questions may be reported in [the GitHub issue tracker for
this project](https://github.com/mrkkrp/assignment/issues).

Pull requests are also welcome.

## License

Copyright © 2024–present Mark Karpov

Distributed under the BSD 3-clause license.
