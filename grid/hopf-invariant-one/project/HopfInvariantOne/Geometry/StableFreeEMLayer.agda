{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableFreeEMLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; ≤-+-≤; ¬-<-zero)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (FinData≃Fin)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Empty as Empty
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations)
open import HopfInvariantOne.Geometry.FiniteProductCohomologyRange using (coordinate-inclusion; coordinate-at-self; coordinate-away)
open import HopfInvariantOne.Algebra.CosimplicialDifferential using (module Summation)
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Matrix
import HopfInvariantOne.Geometry.StableEMLayerCoordinates as Coordinates
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Words

module At {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n m k : ℕ)
  (conn : isConnected (suc n) (typ X))
  (fiber-range : ∀ j → suc n ≤ EMCoordinates.degree L j)
  (map-range : ∀ j → suc m ≤ EMCoordinates.degree L j)
  (simple : ∀ j → 2 ≤ EMCoordinates.degree L j)
  (minimum : ∀ j → suc k ≤ EMCoordinates.degree L j) where
  open EMCoordinates L
  module P = Coordinates.Layer obs n m k conn fiber-range map-range simple minimum using (layer; projection; module In)
  module In (d : ℕ) (stable : d < suc k + suc k) (inside : d ≤ n + m) where
    module C = P.In ℤ/2 d stable inside using (H; equivalence; sum; formula; module C)
    private
      chart : (a : ℕ) → suc k ≤ a → Words.Shift.Chart a d
      chart zero pos = Empty.rec (¬-<-zero pos)
      chart (suc a) pos = Words.Positive.chart a d (≤-trans stable (≤-+-≤ pos pos))
      slot : (j : Fin count) → Words.Shift.Chart (degree j) d
      slot j = chart (degree j) (minimum j)
      slot-equiv : (j : Fin count) → AbGroupEquiv (Words.Words.Total (degree j) d) (Words.Shift.H (degree j) d)
      slot-equiv j = slot j .fst
    module Basis (j : Fin count) = Words.Words (degree j) d using (Total; basis)
    Model : AbGroup ℓ-zero
    Model = ΠAbGroup Basis.Total
    private
      factorwise : AbGroupEquiv Model C.C.family
      factorwise .fst = equivΠCod (λ j → slot-equiv j .fst)
      factorwise .snd = makeIsGroupHom (λ x y → funExt (λ j → IsGroupHom.pres· (slot-equiv j .snd) (x j) (y j)))
      point : Fin count → Pointed₀
      point j = Basis.Total j .fst , AbGroupStr.0g (Basis.Total j .snd)
      enumeration = FinData≃Fin count
      e = enumeration .fst
      read : (j : Fin count) → Words.Shift.H (degree j) d .fst → C.H .fst
      read j = coHomFun∙ d (P.projection j)
      module H = AbGroupStr (C.H .snd)
      same-sum : (l : ℕ) (v : F.Fin l → C.H .fst) → Summation.sumFin C.H l v ≡ Matrix.Sum.total C.H l v
      same-sum zero v = refl
      same-sum (suc l) v = cong (H._+_ (v F.zero)) (same-sum l (λ i → v (F.suc i)))
    equivalence : AbGroupEquiv Model C.H
    equivalence = compGroupEquiv factorwise C.equivalence
    word-vector : (j : Fin count) → Words.Label (degree j) d → Model .fst
    word-vector j w = coordinate-inclusion point j .fst (Basis.basis j w .fst true)
    word : (j : Fin count) → Words.Label (degree j) d → C.H .fst
    word j w = read j (Words.Shift.word (degree j) d w)
    abstract
      formula : (v : Model .fst) → equivalence .fst .fst v ≡ C.sum (λ j → slot-equiv j .fst .fst (v j))
      formula v = C.formula (λ j → slot-equiv j .fst .fst (v j))
      on-word : (j : Fin count) (w : Words.Label (degree j) d) → equivalence .fst .fst (word-vector j w) ≡ word j w
      on-word j = subst (λ j → (w : Words.Label (degree j) d) → equivalence .fst .fst (word-vector j w) ≡ word j w)
        (secEq enumeration j) (at (invEq enumeration j))
        where
        at : (i : F.Fin count) (w : Words.Label (degree (e i)) d) → equivalence .fst .fst (word-vector (e i) w) ≡ word (e i) w
        at i w = formula v ∙ same-sum count terms ∙ Matrix.Sum.sparse C.H i terms away
          ∙ cong (read chosen) (cong (slot-equiv chosen .fst .fst) (coordinate-at-self point chosen z) ∙ slot chosen .snd w)
          where
          chosen : Fin count
          chosen = e i
          z : Basis.Total chosen .fst
          z = Basis.basis chosen w .fst true
          v : Model .fst
          v = word-vector chosen w
          terms : F.Fin count → C.H .fst
          terms u = read (e u) (slot-equiv (e u) .fst .fst (v (e u)))
          away : (u : F.Fin count) → (u ≡ i → Empty.⊥) → terms u ≡ H.0g
          away u ne = cong (read (e u)) (cong (slot-equiv (e u) .fst .fst) (coordinate-away point chosen (e u)
            (λ p → ne (isoFunInjective (equivToIso enumeration) _ _ (sym p))) z)
            ∙ IsGroupHom.pres1 (slot-equiv (e u) .snd)) ∙ IsGroupHom.pres1 (coHomHom∙ d (P.projection (e u)) .snd)
