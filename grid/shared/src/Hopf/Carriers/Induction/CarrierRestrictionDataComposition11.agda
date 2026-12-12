{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataComposition11 where

import Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath11 as Proven
module Construction = Proven.Construction using (module P; mappingComposition11; mappingCompositionPath11)
