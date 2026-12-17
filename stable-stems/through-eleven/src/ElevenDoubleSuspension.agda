{-# OPTIONS --safe --cubical --guardedness #-}
module ElevenDoubleSuspension where

import ElevenAtTwo
import PrimaryReadout
import PrimaryStable
import PrimaryCross
import PrimarySurvival
import PrimaryImage
import PrimaryFactor
import PrimaryCosets
import PrimaryEpsilon
import PrimaryKernel
import ThirdExponent

module Two where
  open ElevenAtTwo public
module Kernel where
  open PrimaryImage public
module Factor where
  open PrimaryFactor public
module Lifts where
  open PrimaryCosets public
module Test = PrimaryReadout.At
module StableTest = PrimaryStable.At
module Cross where
  open PrimaryCross public
module At = PrimarySurvival.At
module Comparison = PrimarySurvival.On
module James = PrimaryEpsilon.On
module Exponents where
  open ThirdExponent public
