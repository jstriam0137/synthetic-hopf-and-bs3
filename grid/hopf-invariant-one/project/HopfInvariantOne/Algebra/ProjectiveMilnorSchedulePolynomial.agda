{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.List.Base as L
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
import HopfInvariantOne.Algebra.MilnorConvolution as Conv
import HopfInvariantOne.Algebra.MilnorWordSubstitution as Word
import HopfInvariantOne.Algebra.MilnorProjection as Milnor

module At (R : CommRing ℓ-zero) (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (S : Type₀) (weight : S → R .fst) where
  open CommRingStr (R .snd)
  module Ring = RingTheory (CommRing→Ring R)
  module C = Conv.Construction R two-zero
  module P = Milnor.InRing R using (generatorProjection)
  module W = Word.Evaluation R two-zero (λ s → P.generatorProjection (weight s)) (λ _ → refl)
  A = R .fst
  twist : S → ℕ → A
  twist s h = C.F.frobenius h (weight s)
  private
    frob-zero : ∀ i → C.F.frobenius i 0r ≡ 0r
    frob-zero zero = refl
    frob-zero (suc i) = cong₂ _·_ (frob-zero i) (frob-zero i) ∙ Ring.0LeftAnnihilates 0r

    last-two : (n : ℕ) (f : ℕ → ℕ → A) → (∀ i j → f (suc (suc i)) j ≡ 0r) →
      C.diagonal (suc n) f ≡ f 1 n + f 0 (suc n)
    last-two zero f unused = refl
    last-two (suc n) f vanish = cong (_+ C.diagonal (suc n) (λ i j → f i (suc j))) (vanish n 0)
      ∙ +IdL _ ∙ last-two n (λ i j → f i (suc j)) (λ i j → vanish i (suc j))

  next : S → (ℕ → A) → ℕ → A
  next s f zero = f 0
  next s f (suc h) = twist s h · f h + f (suc h)

  step : ∀ s w h → W.wordValue (s L.∷ w) h ≡ next s (W.wordValue w) h
  step s w zero = ·IdL _
  step s w (suc h) = last-two h (λ i j → C.F.frobenius j (P.generatorProjection (weight s) i) · W.wordValue w j) (λ i j → cong (_· W.wordValue w j) (frob-zero j) ∙ Ring.0LeftAnnihilates _)
    ∙ cong (twist s h · W.wordValue w h +_) (cong (_· W.wordValue w (suc h)) (C.F.frobenius-one (suc h)) ∙ ·IdL _)

  product : ∀ {r} → (ℕ → A) → V.Vec ℕ r → A
  product f V.[] = 1r
  product f (h V.∷ hs) = f h · product f hs

  predecessors : ∀ {r} → S → V.Vec ℕ r → (V.Vec ℕ r → A) → A
  predecessors s V.[] f = f V.[]
  predecessors s (zero V.∷ hs) f = predecessors s hs (λ v → f (0 V.∷ v))
  predecessors s (suc h V.∷ hs) f = twist s h · predecessors s hs (λ v → f (h V.∷ v))
    + predecessors s hs (λ v → f (suc h V.∷ v))

  private
    move : ∀ (x a b : A) → x · (a · b) ≡ a · (x · b)
    move x a b = ·Assoc x a b ∙ cong (_· b) (·Comm x a) ∙ sym (·Assoc a x b)
    scaled : ∀ {r} s (hs : V.Vec ℕ r) a f →
      predecessors s hs (λ v → a · f v) ≡ a · predecessors s hs f
    scaled s V.[] a f = refl
    scaled s (zero V.∷ hs) a f = scaled s hs a (λ v → f (0 V.∷ v))
    scaled s (suc h V.∷ hs) a f = cong₂ _+_
      (cong (twist s h ·_) (scaled s hs a (λ v → f (h V.∷ v))) ∙ move (twist s h) a _)
      (scaled s hs a (λ v → f (suc h V.∷ v))) ∙ sym (·DistR+ a _ _)

    factors : ∀ {r} s (hs : V.Vec ℕ r) f → predecessors s hs (product f) ≡ product (next s f) hs
    factors s V.[] f = refl
    factors s (zero V.∷ hs) f = scaled s hs (f 0) (product f) ∙ cong (f 0 ·_) (factors s hs f)
    factors s (suc h V.∷ hs) f = cong₂ _+_
      (cong (twist s h ·_) (scaled s hs (f h) (product f)) ∙ ·Assoc (twist s h) (f h) _)
      (scaled s hs (f (suc h)) (product f)) ∙ sym (·DistL+ _ _ _) ∙ cong (next s f (suc h) ·_) (factors s hs f)

  histories : ∀ {r} → L.List S → V.Vec ℕ r → A
  histories L.[] hs = product C.unitSequence hs
  histories (s L.∷ w) hs = predecessors s hs (histories w)

  computes : ∀ {r} w (hs : V.Vec ℕ r) → histories w hs ≡ product (W.wordValue w) hs
  computes L.[] hs = refl
  computes (s L.∷ w) hs = cong (predecessors s hs) (funExt (computes w)) ∙ factors s hs (W.wordValue w)
    ∙ cong (λ v → product v hs) (funExt λ h → sym (step s w h))

  coproduct : ∀ {r} u v (hs : V.Vec ℕ r) → histories (u L.++ v) hs
    ≡ product (C.convolution (W.wordValue u) (W.wordValue v)) hs
  coproduct u v hs = computes (u L.++ v) hs ∙ cong (λ f → product f hs) (funExt (W.append-value u v))
