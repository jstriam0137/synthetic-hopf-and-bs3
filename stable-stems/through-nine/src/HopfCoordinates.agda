{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfCoordinates where

-- Put the axis that disappears under E₈ last. The surviving axes are
-- the octonionic projection of η² and the three lower suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupIso→GroupEquiv; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import StableSecond using (eta-square-map)
open import SecondStem using (second-stem; second-stem-at-one)
open import BS3OctonionicProjection using (projection)
open import MuClassification using (C₂; Candidate; exists)
open import SixClassification using (P; at-six)
open import SevenFibre using (E₆)
open import SevenLift using (a)
open import SevenLiftDeath using (E₇; E₈; killed)
open import SevenClassification using (Q; at-seven; suspended; extra)
import NextTargets
import OctonionicSplitting as Oct
import NineHopfRim as Rim
import BinaryQuotient

A₈ = π'Gr 16 (S₊∙ 8)
A₉ = π'Gr 17 (S₊∙ 9)
V = DirProd C₂ P
U = DirProd V C₂

associate : (X Y Z : Group₀) → GroupEquiv (DirProd (DirProd X Y) Z) (DirProd X (DirProd Y Z))
associate X Y Z = GroupIso→GroupEquiv
  (iso (λ { ((x , y) , z) → x , y , z }) (λ { (x , y , z) → (x , y) , z })
    (λ _ → refl) (λ _ → refl) , makeIsGroupHom (λ _ _ → refl))

at-eight : Candidate → GroupEquiv U A₈
at-eight c = compGroupEquiv (associate C₂ P C₂)
  (compGroupEquiv (GroupEquivDirProd idGroupEquiv (at-seven c)) NextTargets.seventeen-eight)

private
  open IsGroupHom
  module A = GroupStr (snd A₈)
  o = GroupStr.1g (snd C₂)
  z = GroupStr.1g (snd P)
  post = π'∘∙Hom 16 projection

ση² = fst post ST.∣ eta-square-map 11 ∣₂

abstract
  hopf : (c : Candidate) → fst (fst (at-eight c)) (((1 , tt) , z) , o) ≡ ση²
  hopf c = Oct.formula 15 (fst (fst (second-stem 11)) (1 , tt)) (fst (fst (at-seven c)) (z , o))
    ∙ cong₂ A._·_
    (cong (fst post) (second-stem-at-one 11))
    (cong (fst E₇) (pres1 (snd (at-seven c))) ∙ pres1 (snd E₇)) ∙ A.·IdR _

  suspension : (c : Candidate) (x : fst P) (b : fst C₂) →
    fst (fst (at-eight c)) ((o , x) , b) ≡ fst E₇ (fst (fst (at-seven c)) (x , b))
  suspension c x b = Oct.formula 15 (fst (fst (second-stem 11)) o) (fst (fst (at-seven c)) (x , b))
    ∙ cong (A._· fst E₇ (fst (fst (at-seven c)) (x , b)))
    (cong (fst post) (pres1 (snd (second-stem 11))) ∙ pres1 (snd post)) ∙ A.·IdL _

  last : (c : Candidate) → fst (fst (at-eight c)) ((o , z) , (1 , tt)) ≡ fst E₇ a
  last c = suspension c z (1 , tt) ∙ cong (fst E₇) (extra c)

  dies : (c : Candidate) → fst E₈ (fst (fst (at-eight c)) ((o , z) , (1 , tt))) ≡ 1π' 18
  dies c = cong (fst E₈) (last c) ∙ killed

private
  module Quotient (c : Candidate) =
    BinaryQuotient.Drop V A₈ A₉ (at-eight c) E₈ Rim.onto Rim.bound (dies c)

at-nine : Candidate → GroupEquiv V A₉
at-nine = Quotient.equivalence

abstract
  through : (c : Candidate) (v : fst V) →
    fst (fst (at-nine c)) v ≡ fst E₈ (fst (fst (at-eight c)) (v , o))
  through = Quotient.formula

  project : (c : Candidate) (v : fst V) (b : fst C₂) →
    fst E₈ (fst (fst (at-eight c)) (v , b)) ≡ fst (fst (at-nine c)) v
  project = Quotient.project

  first : (c : Candidate) → fst (fst (at-nine c)) ((1 , tt) , z) ≡ fst E₈ ση²
  first c = through c ((1 , tt) , z) ∙ cong (fst E₈) (hopf c)

  from-six : (c : Candidate) (x : fst P) → fst (fst (at-nine c)) (o , x)
    ≡ fst E₈ (fst E₇ (fst E₆ (fst (fst (at-six c)) x)))
  from-six c x = through c (o , x) ∙ cong (fst E₈) (suspension c x o ∙ cong (fst E₇) (suspended c x))

  seventeen-eight : T.∥ GroupEquiv U A₈ ∥₁
  seventeen-eight = T.map at-eight exists

  eighteen-nine : T.∥ GroupEquiv V A₉ ∥₁
  eighteen-nine = T.map at-nine exists
