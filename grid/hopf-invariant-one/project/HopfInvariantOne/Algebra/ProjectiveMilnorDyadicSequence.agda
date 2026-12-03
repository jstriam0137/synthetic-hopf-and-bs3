{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveMilnorDyadicSequence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; +-suc; +-zero) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc; pred-≤-pred; ¬-<-zero)
import Cubical.Data.List as L
import Cubical.Data.Vec.Base as V
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
import HopfInvariantOne.Algebra.ProjectiveMilnorForwardHistories as Hist
import HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial as Sched
import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep as M

module At (R : CommRing ℓ-zero) (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (S : Type₀) (weight : S → R .fst) where
  open CommRingStr (R .snd)
  module Ring = RingTheory (CommRing→Ring R)
  module T = Hist.At R two-zero S weight using (single; mark; diagonal-input; factor; forward)
  module Q = Sched.At R two-zero S weight using (module C; module W; module P; twist; product)
  module C = Q.C
  module W = Q.W
  A = R .fst
  reverse : L.List S → L.List S
  reverse L.[] = L.[]
  reverse (s L.∷ w) = reverse w L.++ (s L.∷ L.[])
  private
    first-only : ∀ n (f : ℕ → ℕ → A) → (∀ i j → f i (suc j) ≡ 0r) → C.diagonal n f ≡ f n 0
    first-only zero f vanish = refl
    first-only (suc n) f vanish = cong (f (suc n) 0 +_) (C.diagonal-cong n _ (λ _ _ → 0r) vanish ∙ C.diagonal-zero n) ∙ +IdR _
    inner : ∀ w s h → W.wordValue (w L.++ (s L.∷ L.[])) (suc h) ≡
      W.wordValue w (suc h) + weight s · C.F.frobenius 1 (W.wordValue w h)
    inner w s h = W.append-value w (s L.∷ L.[]) (suc h)
      ∙ C.diagonal-cong (suc h) _ (λ i j → C.F.frobenius j (W.wordValue w i) · Q.P.generatorProjection (weight s) j)
        (λ i j → cong (C.F.frobenius j (W.wordValue w i) ·_) (W.single-value s j))
      ∙ cong₂ _+_ (·IdR _) (first-only h (λ i j → C.F.frobenius (suc j) (W.wordValue w i) · Q.P.generatorProjection (weight s) (suc j))
        (λ i j → Ring.0RightAnnihilates _ ) ∙ ·Comm _ _)
    missed : ∀ s k → k < s → T.mark s k ≡ 0r
    missed zero k none = Empty.rec (¬-<-zero none)
    missed (suc s) zero lt = refl
    missed (suc s) (suc k) lt = missed s k (pred-≤-pred lt)
    below : ∀ w s k → k < s → T.single w s k ≡ 0r
    below L.[] s k lt = missed s k lt
    below (a L.∷ w) s k lt = cong₂ _+_ (below w s k lt) (cong (Q.twist a s ·_) (below w (suc s) k (≤-suc lt)) ∙ Ring.0RightAnnihilates _) ∙ +IdR 0r
    same : ∀ s → T.mark s s ≡ 1r
    same zero = refl
    same (suc s) = same s
    base : ∀ s h → T.mark s (h +ℕ s) ≡ C.F.frobenius s (C.unitSequence h)
    base s zero = same s ∙ sym (C.F.frobenius-one s)
    base zero (suc h) = refl
    base (suc s) (suc h) = cong (T.mark s) (+-suc h s) ∙ base s (suc h)
      ∙ IsCommRingHom.pres0 (C.F.frobeniusHom s .snd) ∙ sym (IsCommRingHom.pres0 (C.F.frobeniusHom (suc s) .snd))
    double : ∀ s x → C.F.frobenius s (C.F.frobenius 1 x) ≡ C.F.frobenius (suc s) x
    double s x = C.frobenius-compose s 1 x ∙ cong (λ h → C.F.frobenius h x) (+-suc s 0 ∙ cong suc (+-zero s))

  scalar : ∀ w s h → T.single w s (h +ℕ s) ≡ C.F.frobenius s (W.wordValue (reverse w) h)
  scalar L.[] s h = base s h
  scalar (a L.∷ w) s zero = cong₂ _+_ (scalar w s 0) (cong (Q.twist a s ·_) (below w (suc s) s ≤-refl) ∙ Ring.0RightAnnihilates _) ∙ +IdR _
    ∙ cong (C.F.frobenius s) (W.word-zero (reverse w) ∙ sym (W.word-zero (reverse (a L.∷ w))))
  scalar (a L.∷ w) s (suc h) = cong₂ _+_ (scalar w s (suc h)) (cong (Q.twist a s ·_)
    (cong (T.single w (suc s)) (sym (+-suc h s)) ∙ scalar w (suc s) h ∙ sym (double s (W.wordValue (reverse w) h)))
    ∙ sym (C.F.frobenius-multiplicative s _ _))
    ∙ sym (C.F.frobenius-additive s _ _) ∙ cong (C.F.frobenius s) (sym (inner (reverse w) a h))

  private
    factors : ∀ {n} w (hs : M.Heights n) → T.diagonal-input (T.single w) (V.replicate 0) hs ≡ Q.product (W.wordValue (reverse w)) hs
    factors w V.[] = refl
    factors w (h V.∷ hs) = cong₂ _·_ (cong (T.single w 0) (sym (+-zero h)) ∙ scalar w 0 h) (factors w hs)

  actual-polynomial : ∀ {n} w (hs : M.Heights n) → T.forward w (V.replicate 0) hs ≡ Q.product (W.wordValue (reverse w)) hs
  actual-polynomial w hs = T.factor w (V.replicate 0) hs ∙ factors w hs
