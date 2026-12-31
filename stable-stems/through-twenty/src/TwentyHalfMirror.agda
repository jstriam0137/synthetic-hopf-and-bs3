{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyHalfMirror where

-- Reverse the triple bracket at the level of shared nullhomotopies.
-- The sign on the middle η disappears since η has order two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module TwentyMirrorAxes where
  -- Joining x₁₅, η₁₀ and ν₁₉ gives the two opposite brackets on S⁴⁶.
  -- The only negative orientation occurs in the reversed middle map.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.HITs.Join using (join→)
  open import Cubical.HITs.Susp using (north)
  open import Cubical.HITs.Sn.Base using (S₊; ptSn)
  open import SuspensionComposition using (S; module Along)
  open import SphereJoinRow using (module Vertical; horizontal; up)
  open import TodaMirror using (Mirror)
  open import ThreeFactorMirror using (module Adjacent)
  open Adjacent using (Null; split-left; split-right; joined)

  module At (a : S 29 →∙ S 14) (d : S 10 →∙ S 9) (s : S 21 →∙ S 18) where
    module D = Vertical 10 9 29 d refl refl (Along.ordinary 10 9 29 d) refl using (even; positive)
    module E = Vertical 10 9 14 d refl refl (Along.ordinary 10 9 14 d) refl using (odd; opposite)
    module G = Vertical 21 18 9 s refl refl (Along.ordinary 21 18 9 s) refl using (even; positive)
    module R = Vertical 21 18 41 s refl refl (Along.ordinary 21 18 41 s) refl using (even; positive)
    module L = Vertical 21 18 25 s refl refl (Along.ordinary 21 18 25 s) refl using (even; positive)

    a₀ = up 29 14 9 a
    a₁ = up 29 14 10 a
    d₀ = up 10 9 21 d

    F = up 40 25 18 a₀
    K = up 41 26 21 a₁
    d₁ = up 41 40 18 D.positive
    d₂ = up 26 25 21 E.opposite
    G₁ = R.positive
    G₂ = L.positive

    private
      abstract
        left : (a₀ ∘∙ D.positive ≡ const∙ _ _) → Null (join→ (fst a) (fst d))
        left t = subst Null (sym (split-left (fst a) (fst d))) (transport
          (λ i → Null (horizontal 29 14 9 a (~ i) ∘ D.even 315 refl (~ i))) (north , λ x i → fst (t i) x))

        right : (G.positive ∘∙ d₀ ≡ const∙ _ _) → Null (join→ (fst d) (fst s))
        right t = subst Null (sym (split-right (fst d) (fst s))) (transport
          (λ i → Null (G.even 205 refl (~ i) ∘ horizontal 10 9 21 d (~ i))) (north , λ x i → fst (t i) x))

        inner : Null (join→ (fst a) (fst d)) → Null (join→ (fst d) (fst s)) →
          Mirror (join→ (fst a₀) (idfun _)) (join→ (fst D.positive) (idfun _))
            (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
            (join→ (fst E.opposite) (idfun _)) (join→ (fst a₁) (idfun _))
        inner l r = transport (λ i → Mirror
          (join→ (horizontal 29 14 9 a i) (idfun _)) (join→ (D.even 315 refl i) (idfun _))
          (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
          (join→ (E.odd 157 refl i) (idfun _)) (join→ (horizontal 29 14 10 a i) (idfun _)))
          (joined (fst a) (fst d) (fst s) north l r)

    abstract
      diagram : (p : a₀ ∘∙ D.positive ≡ const∙ _ _) (t : G.positive ∘∙ d₀ ≡ const∙ _ _) →
        Mirror (fst F) (fst d₁) (fst G₁) (fst G₂) (fst d₂) (fst K)
      diagram p q = transport (λ i → Mirror
          (horizontal 40 25 18 a₀ i) (horizontal 41 40 18 D.positive i) (R.even 861 refl i)
          (L.even 533 refl i) (horizontal 26 25 21 E.opposite i) (horizontal 41 26 21 a₁ i))
        (inner (left p) (right q))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (S; raise; iterate; module Along; module Post)
open import JoinInterchange using (normalize-many)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import VanishingClient using (fourth)
import StableIterate
import IndexedSuspensions as I
import ReadSuspensions as Read

import TodaMirror
open ST using (∣_∣₂)
open IsGroupHom

module At (a : S 29 →∙ S 14) (d : S 10 →∙ S 9) (s : S 21 →∙ S 18) where
  private module Ax = TwentyMirrorAxes.At a d s using (module D; module G; a₀; diagram; d₀; d₂)
  F = raise 29 14 31 a
  D = raise 10 9 51 d
  G = raise 21 18 43 s
  H = raise 21 18 27 s
  E = raise 10 9 39 d
  K = raise 29 14 35 a
  module Target = TodaMirror.On
    (isConnectedSubtr 3 44 (sphereConnected 46))
    (isConnectedSubtr 3 59 (sphereConnected 61))
    (isConnectedSubtr 3 47 (sphereConnected 49))
    F D G H E K

  private
    Y = π'Gr 25 (S 24)
    module B = GroupStr (snd Y)
    t = Along.ordinary 10 9 15 d

    abstract
      same : (k : ℕ) (v : S 25 →∙ S 24) →
        ∣ Along.ordinary 25 24 k (-Π v) ∣₂ ≡ ∣ Along.ordinary 25 24 k v ∣₂
      same k v = sym (Along.computes 25 24 k (-Π v)) ∙ cong (fst (iterate 25 24 k))
        (sym (GroupTheory.invUniqueL Y {g = ∣ v ∣₂} {h = ∣ v ∣₂} (cong (∣ v ∣₂ B.·_) (sym (B.·IdR ∣ v ∣₂))
          ∙ Chart.period 1 Y (first 22) ∣ v ∣₂))) ∙ Along.computes 25 24 k v

      negative : ∣ Ax.d₂ ∣₂ ≡ ∣ E ∣₂
      negative = same 24 t ∙ cong ∣_∣₂ (normalize-many 10 9 39 d)

      adjust : fst Ax.d₂ ≡ fst E → Ax.a₀ ∘∙ Ax.D.positive ≡ const∙ _ _ →
        Ax.G.positive ∘∙ Ax.d₀ ≡ const∙ _ _ → Target.Info
      adjust t p q = transport (λ i → TodaMirror.Mirror
        (fst (normalize-many 29 14 31 a i)) (fst (normalize-many 10 9 51 d i)) (fst (normalize-many 21 18 43 s i))
        (fst (normalize-many 21 18 27 s i)) (t i) (fst (normalize-many 29 14 35 a i))) (Ax.diagram p q)

      first-axis : raise 40 25 20 (raise 29 14 11 a) ≡ F
      first-axis = I.Maps.unpack 60 45 (raise 40 25 20 (raise 29 14 11 a)) F (sym (I.combine 29 14 11 20 a))

      middle-axis : raise 41 40 20 (raise 10 9 31 d) ≡ D
      middle-axis = I.Maps.unpack 61 60 (raise 41 40 20 (raise 10 9 31 d)) D (sym (I.combine 10 9 31 20 d))

      left : ∣ F ∘∙ D ∣₂ ≡ 1π' 62 → ∣ Ax.a₀ ∘∙ Ax.D.positive ∣₂ ≡ 1π' 42
      left p = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 29 14 11 a) (normalize-many 10 9 31 d))
        ∙ StableIterate.At.mono 41 25 8 refl 20 ∣ raise 29 14 11 a ∘∙ raise 10 9 31 d ∣₂
          (Post.natural 41 40 25 (raise 29 14 11 a) 20 ∣ raise 10 9 31 d ∣₂
           ∙ cong (fst (π'∘∙Hom 61 (raise 40 25 20 (raise 29 14 11 a)))) (Read.on-map 41 40 20 (raise 10 9 31 d))
           ∙ cong ∣_∣₂ (cong₂ _∘∙_ first-axis middle-axis) ∙ p)

      right : ∣ Ax.G.positive ∘∙ Ax.d₀ ∣₂ ≡ 1π' 34
      right = isContr→isProp (fourth 24) ∣ Ax.G.positive ∘∙ Ax.d₀ ∣₂ (1π' 34)

  abstract
    compare : ∣ F ∘∙ D ∣₂ ≡ 1π' 62 → T.∥ Target.Result ∥₁
    compare p = T.rec T.squash₁ (λ t → T.rec2 T.squash₁ (λ v w → Target.compare (adjust (cong fst t) v w))
      (Iso.fun ST.PathIdTrunc₀Iso (left p)) (Iso.fun ST.PathIdTrunc₀Iso right))
      (Iso.fun ST.PathIdTrunc₀Iso negative)
