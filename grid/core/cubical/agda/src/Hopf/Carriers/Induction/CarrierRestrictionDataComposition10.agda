{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataComposition10 where

import Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath10 as Proven
module Construction = Proven.Construction using (module P; mappingComposition10; mappingCompositionPath10)
