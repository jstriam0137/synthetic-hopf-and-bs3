{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedEvaluation where

-- A suspended test map cannot distinguish two extensions if it
-- annihilates the image of the connecting map. Work on the loop side
-- of the adjunction so that all restrictions are group homomorphisms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; idIso; compIso)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso; suspFun∙; Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Puppe using (Maps; module Loops; module Suspended)
open import SuspendedClasses using (S; up∙)
open ST using (∣_∣₂)
open IsGroupHom

private
  module Difference {A B C D : Group₀}
    (i : GroupHom A B) (r : GroupHom B C) (h : GroupHom B D)
    (exact : (x : fst B) → isInKer r x → isInIm i x)
    (constant : (x y : fst A) → fst h (fst i x) ≡ fst h (fst i y)) where
    module X = GroupStr (snd B)
    module V = GroupStr (snd C)
    module U = GroupStr (snd D)
    opaque
      same : (x y : fst B) → fst r x ≡ fst r y → fst h x ≡ fst h y
      same x y p = GroupTheory.·CancelR D (fst h (X.inv y))
        (sym (pres· (snd h) x (X.inv y)) ∙ T.rec (U.is-set _ _)
          (λ { (v , t) → cong (fst h) (sym t) ∙ constant v (GroupStr.1g (snd A))
            ∙ cong (fst h) (pres1 (snd i) ∙ sym (X.·InvR y)) })
          (exact (x X.· X.inv y) (pres· (snd r) x (X.inv y)
            ∙ cong₂ V._·_ p (presinv (snd r) y) ∙ V.·InvR _))
          ∙ pres· (snd h) y (X.inv y))

  inject : {X Y : Type₀} (e : Iso X Y) {x y : X} → Iso.fun e x ≡ Iso.fun e y → x ≡ y
  inject e {x} {y} p = sym (Iso.ret e x) ∙ cong (Iso.inv e) p ∙ Iso.ret e y

  loops : ℕ → Pointed₀ → Pointed₀
  loops zero Y = Y
  loops (suc k) Y = loops k (Ω Y)

  pre : {X B Y : Pointed₀} → X →∙ B → Maps B Y → Maps X Y
  pre g = ST.map (_∘∙ g)

  one : (X Y : Pointed₀) → Iso (Maps X (Ω Y)) (Maps (Susp∙ (typ X)) Y)
  one X Y = ST.setTruncIso ΩSuspAdjointIso

  adj : (k : ℕ) (X Y : Pointed₀) → Iso (Maps X (loops k Y)) (Maps (S k X) Y)
  adj zero X Y = idIso
  adj (suc k) X Y = compIso (adj k X (Ω Y)) (one (S k X) Y)

  opaque
    step : {X B Y : Pointed₀} (g : X →∙ B) (v : Maps B (Ω Y)) →
      Iso.fun (one X Y) (pre g v) ≡ pre (suspFun∙ (fst g)) (Iso.fun (one B Y) v)
    step {X} {B} {Y} g = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (Iso.fun (one X Y)) (cong ∣_∣₂ (cong (_∘∙ g) (sym (Iso.ret ΩSuspAdjointIso u))))
        ∙ Suspended.natural X Y g (Iso.fun ΩSuspAdjointIso u)

    natural : {X B Y : Pointed₀} (k : ℕ) (g : X →∙ B) (v : Maps B (loops k Y)) →
      Iso.fun (adj k X Y) (pre g v) ≡ pre (up∙ k g) (Iso.fun (adj k B Y) v)
    natural zero g v = refl
    natural {X} {B} {Y} (suc k) g v = cong (Iso.fun (one (S k X) Y))
      (natural {Y = Ω Y} k g v) ∙ step (up∙ k g) (Iso.fun (adj k B (Ω Y)) v)

module At {A B Z : Pointed₀} (f : A →∙ B) (Y : Pointed₀) where
  private
    module L = Loops (loops 7 Y)
    module K = L.Cone f
    M = K.C.Cofiber
    p = K.C.quotient
    q = connecting∙ (fst f)
    a = adj 8 M Y
    t = adj 8 (Susp∙ (typ A)) Y
    abstract
      read : {X : Pointed₀} (g : X →∙ M) (x : Maps M (loops 8 Y)) →
        Iso.fun (adj 8 X Y) (fst (L.pull g) x) ≡ pre (up∙ 8 g) (Iso.fun a x)
      read g x = natural {Y = Y} 8 g x

  module Test (z : Z →∙ M)
    (constant : (u v : Maps (S 8 (Susp∙ (typ A))) Y) →
      pre (up∙ 8 z) (pre (up∙ 8 q) u) ≡ pre (up∙ 8 z) (pre (up∙ 8 q) v)) where
    private
      opaque
        chain : (x : fst (L.H (Susp∙ (typ A)))) →
          Iso.fun (adj 8 Z Y) (fst (L.pull z) (fst K.boundary x)) ≡
          pre (up∙ 8 z) (pre (up∙ 8 q) (Iso.fun t x))
        chain x = read z (fst K.boundary x) ∙ cong (pre (up∙ 8 z)) (natural {Y = Y} 8 q x)

        stable : (x y : fst (L.H (Susp∙ (typ A)))) →
          fst (L.pull z) (fst K.boundary x) ≡ fst (L.pull z) (fst K.boundary y)
        stable x y = inject (adj 8 Z Y) (chain x ∙ constant (Iso.fun t x) (Iso.fun t y) ∙ sym (chain y))
      module D = Difference K.boundary (L.pull p) (L.pull z) (λ x → ker∈im (K.exact x)) stable

    opaque
      same : (x y : Maps (S 8 M) Y) → pre (up∙ 8 p) x ≡ pre (up∙ 8 p) y →
        pre (up∙ 8 z) x ≡ pre (up∙ 8 z) y
      same x y p₀ = sym (project z x) ∙ cong (Iso.fun (adj 8 Z Y))
        (D.same (Iso.inv a x) (Iso.inv a y)
          (inject (adj 8 B Y) (project p x ∙ p₀ ∙ sym (project p y)))) ∙ project z y
        where
        project : {X : Pointed₀} (g : X →∙ M) (v : Maps (S 8 M) Y) →
          Iso.fun (adj 8 X Y) (fst (L.pull g) (Iso.inv a v)) ≡ pre (up∙ 8 g) v
        project g v = read g (Iso.inv a v) ∙ cong (pre (up∙ 8 g)) (Iso.sec a v)
