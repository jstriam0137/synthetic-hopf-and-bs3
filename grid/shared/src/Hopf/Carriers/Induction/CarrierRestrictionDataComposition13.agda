{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataComposition13 where

import Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath13 as Proven
module Construction = Proven.Construction using (module P; mappingComposition13; mappingCompositionPath13)
