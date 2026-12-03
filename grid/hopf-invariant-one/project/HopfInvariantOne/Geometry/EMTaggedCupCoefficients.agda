{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMTaggedCupCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomFun; coHomHom)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
open PlusBis

module Tag (P : Type₀) where
  module A = Mon.At P using (raw; tag; module P; assoc; idl; idr)
  Class = A.P.Class
  pull : {Y : Type₀} (f : P → Y) → Mon.At.P.Class Y → Class
  pull f (d , c) = d , coHomFun d f c
  pull-raw : {Y : Type₀} (f : P → Y) (u v : Mon.At.P.Class Y) → pull f (Mon.At.raw Y u v) ≡ A.raw (pull f u) (pull f v)
  pull-raw {Y} f (p , u) (q , v) = cong (A.tag (p +' q)) (law u v)
    where
    law : (u : Mon.At.H Y p) (v : Mon.At.H Y q) → coHomFun (p +' q) f (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} u v) ≡
      Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} (coHomFun p f u) (coHomFun q f v)
    law = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)
  composite : {Y Z : Type₀} (f : P → Y) (g : Y → Z) (v : Mon.At.P.Class Z) → pull f ((v .fst , coHomFun (v .fst) g (v .snd))) ≡ pull (λ x → g (f x)) v
  composite {Y} {Z} f g (d , u) = cong (A.tag d) (law u)
    where
    law : (u : Mon.At.H Z d) → coHomFun d f (coHomFun d g u) ≡ coHomFun d (λ x → g (f x)) u
    law = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
  module Read (Vg : AbGroup ℓ-zero) where
    Coordinates = (d : ℕ) → AbGroupHom (coHomGr d ℤ/2 P) Vg
    read : Coordinates → Class → Vg .fst
    read ρ (d , u) = ρ d .fst u
    private
      left : (p q : ℕ) → Mon.At.H P p → AbGroupHom (coHomGr q ℤ/2 P) (coHomGr (p +' q) ℤ/2 P)
      left p q u = (λ y → Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} u y) , makeIsGroupHom (Cup.distrL⌣ {G'' = ℤ/2Ring} p q u)
      right : (p q : ℕ) → Mon.At.H P q → AbGroupHom (coHomGr p ℤ/2 P) (coHomGr (p +' q) ℤ/2 P)
      right p q u = (λ y → Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} y u) , makeIsGroupHom λ y z → Cup.distrR⌣ {G'' = ℤ/2Ring} p q y z u
    prefix suffix : Coordinates → Class → Coordinates
    prefix ρ (p , u) q = compGroupHom (left p q u) (ρ (p +' q))
    suffix ρ (q , u) p = compGroupHom (right p q u) (ρ (p +' q))
