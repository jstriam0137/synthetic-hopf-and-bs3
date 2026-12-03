{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeSlotContexts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomFun; coHomHom)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
import HopfInvariantOne.Geometry.EMSquarefreeExternalTerms as E
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
open PlusBis

open import HopfInvariantOne.Geometry.EMTaggedCupCoefficients public using (module Tag)

module At (n : ℕ) where
  module Eₙ = E.At n
  module M = Eₙ.M
  module In {l : ℕ} (ks : V.Vec ℕ l) (v : M.S.family ks) (laws : M.primitive-family ks v) where
    X = M.G.X
    word : Mask l → M.G.U.C.Class
    word m = weight ks m , M.S.product ks v m
    module On (P : Type₀) (Vg : AbGroup ℓ-zero) where
      module T = Tag P using (module A; Class; pull; pull-raw; composite)
      module R = Tag.Read P Vg using (Coordinates; read; prefix; suffix)
      module S = Tag (X × X) using (module Read; pull)
      merge : (ρ : R.Coordinates) (f g : P → X) (m : Mask l) (tail : T.Class) →
        R.read ρ (T.A.raw (T.pull (λ z → M.G.add (f z , g z)) (word m)) tail)
        ≡ C.sum m Vg (λ t → R.read ρ (T.A.raw (T.pull f (word (E.masks m t .fst))) (T.A.raw (T.pull g (word (E.masks m t .snd))) tail)))
      merge ρ f g m tail = cong (λ z → R.read ρ (T.A.raw z tail)) (sym (T.composite both M.G.add (word m)))
        ∙ Eₙ.coefficient Vg coeff ks v laws m ∙ cong (C.sum m Vg) (funExt each)
        where
        both : P → X × X
        both a = f a , g a
        coeff : S.Read.Coordinates Vg
        coeff d = compGroupHom (coHomHom {G = ℤ/2} d both) (R.suffix ρ tail d)
        each : (t : C.Choice m) → let a = E.masks m t .fst ; b = E.masks m t .snd in
          S.Read.read Vg coeff (Eₙ.tensor ks v a b) ≡ R.read ρ (T.A.raw (T.pull f (word a)) (T.A.raw (T.pull g (word b)) tail))
        each t = cong (R.read ρ) (cong (λ h → T.A.raw h tail) (T.pull-raw both (S.pull fst (word a)) (S.pull snd (word b))
          ∙ cong₂ T.A.raw (T.composite both fst (word a)) (T.composite both snd (word b)))
          ∙ sym (T.A.assoc (T.pull f (word a)) (T.pull g (word b)) tail))
          where
          a = E.masks m t .fst
          b = E.masks m t .snd
