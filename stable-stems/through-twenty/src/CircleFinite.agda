{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleFinite where

-- Incidence pairs give a nonzero annihilator without evaluating
-- its magnitude. Keep the integer abstract throughout the induction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale)
open import StemSeven.PairCollapse using (pair; inc; collapse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MooreUnitLayers using (DegreeOf)
open import MooreLoopPower using (module On; Kills; module Layer; zero)

module Degree (n : ℕ) where
  A = π'Gr (suc n) (S₊∙ 3)
  V = Sphere.value n
  Good : (L → L) → Type₀
  Good w = Σ[ d ∈ ℕ ] ((v : S₊ (suc n) → L) → V (w ∘ v) ≡ pos (suc d) ℤ[ A ]· V v)
  Stage : Type₀ → Type₀
  Stage X = Σ[ w ∈ (L → L) ] Good w × Kills w X

  private
    twice : ℕ → L → L
    twice d = power d ∘ power d

    abstract
      single : (k : ℕ) → Good (power (suc k))
      single k = k , scale n (suc k)

      composed : (u w : L → L) → Good u → Good w → Good (u ∘ w)
      composed u w (d , t) (b , c) = (b + d · suc b) , λ v →
        t (w ∘ v) ∙ cong (pos (suc d) ℤ[ A ]·_) (c v)
        ∙ sym (multiply A (V v) (suc d) (suc b))

  abstract
    start : (r k : ℕ) (u : S₊ (suc r) → S₊ (suc r)) →
      DegreeOf r u (suc k) → Stage (P.cofib u)
    start r k u deg = twice (suc k) , composed (power (suc k)) (power (suc k)) (single k) (single k) ,
      On.move r k u deg (twice (suc k)) (On.square r (suc k))

    next : {X : Type₀} (r k : ℕ) (u : S₊ (2 + r) → X) (v : S₊ (3 + r) → P.cofib u) →
      DegreeOf (2 + r) (collapse ∘ v) (suc k) → Stage X → Stage (P.cofib v)
    next r k u v d (w , c , h) = (fst a ∘ w) ,
      composed (fst a) w (fst (snd a)) c ,
      Layer.combine (inc v ∘ inc u) (fst a) w h (snd (snd a))
      where
      a : Stage (P.cofib (inc v ∘ inc u))
      a = subst Stage (sym (ua (pair u v))) (start (2 + r) k (collapse ∘ v) d)

    bound : {X : Type₀} → Stage X → (h : X → L) →
      Σ[ d ∈ ℕ ] ((v : S₊ (suc n) → X) → Period (suc d) A (V (h ∘ v)))
    bound (w , (d , c) , t) h = d , λ v → sym (c (h ∘ v))
      ∙ zero n _ (T.map (λ q x → q (v x)) (t h))
