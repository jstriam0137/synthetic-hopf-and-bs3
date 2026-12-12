{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataComposition14 where

import Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath14 as Proven
module Construction = Proven.Construction using (module P; mappingComposition14; mappingCompositionPath14)
