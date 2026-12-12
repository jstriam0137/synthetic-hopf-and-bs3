{-# OPTIONS --safe --cubical --guardedness #-}
module MixedProjectiveMapCross where

import MixedProjectiveMapAxes as Axes
import TorusEulerSquare as Euler
import MixedProductSquare as Product

-- The restriction of the tensor product to the marked bottom spheres.
open Product.On Axes.line Axes.model Euler.c Axes.line-signed Axes.model-signed
  public using (pair; square; square-is-signed-double-cross)
