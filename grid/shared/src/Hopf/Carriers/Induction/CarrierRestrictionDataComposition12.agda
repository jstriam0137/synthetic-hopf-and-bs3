{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataComposition12 where

import Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath12 as Proven
module Construction = Proven.Construction using (module P; mappingComposition12; mappingCompositionPath12)
