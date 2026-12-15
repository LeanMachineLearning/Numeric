/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric

/-! # Tests of printing, against NumPy 2.5.5's output -/

open Numeric

#guard formatFloat 0.1 == "0.1"
#guard formatFloat (1 / 3) == "0.3333333333333333"
#guard formatFloat 1e-5 == "1e-05"
#guard formatFloat (-0.0) == "-0."
#guard formatFloat 5e-324 == "5e-324"
#guard formatFloat 1.7976931348623157e308 == "1.7976931348623157e+308"
#guard formatFloat 1e16 == "1e+16"
#guard formatFloat 123.25 == "123.25"

-- `str(np.array([[1, 2.5, -3], [0.1, 1e20, 1.5e-5]]))`
#guard toString (NDArray.ofArray [2, 3] #[1, 2.5, -3, 0.1, 1e20, 1.5e-5] rfl : NDArray Float) ==
  "[[ 1.0e+00  2.5e+00 -3.0e+00]\n [ 1.0e-01  1.0e+20  1.5e-05]]"
-- `str(np.array([1., 2.5, -3.]))`
#guard toString (NDArray.ofArray [3] #[1, 2.5, -3] rfl : NDArray Float) == "[ 1.   2.5 -3. ]"
-- `str(np.array([1/3]))`
#guard toString (NDArray.ofArray [1] #[1 / 3] rfl : NDArray Float) == "[0.33333333]"
-- `str(np.array([[1, -20], [300, 4]]))`
#guard toString (NDArray.ofArray [2, 2] #[1, -20, 300, 4] rfl : NDArray Int64) == "[[  1 -20]\n [300   4]]"
-- `str(np.arange(8.).reshape(2, 2, 2))`
#guard toString (NDArray.ofArray [2, 2, 2] #[0, 1, 2, 3, 4, 5, 6, 7] rfl : NDArray Float) ==
  "[[[0. 1.]\n  [2. 3.]]\n\n [[4. 5.]\n  [6. 7.]]]"
-- `str(np.arange(2000.))`
#guard toString (NDArray.ofFn [2000] fun i _ => (i.headD 0).toFloat : NDArray Float) ==
  "[0.000e+00 1.000e+00 2.000e+00 ... 1.997e+03 1.998e+03 1.999e+03]"
-- `str(np.array([True, False]))`
#guard toString (NDArray.ofArray [2] #[true, false] rfl : NDArray Bool) == "[ True False]"
