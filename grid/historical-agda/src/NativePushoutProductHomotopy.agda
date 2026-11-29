{-# OPTIONS --safe --cubical #-}

-- UNCOMPILED extension of the accepted product recursor.
-- A full comparison includes the cube between mixed squares. Corner-only
-- comparisons are deliberately insufficient for constructing Comparison.
module NativePushoutProductHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import NativePushoutProductRecursor as Rec

module Product
  {A B C A' B' C' Z : Type₀}
  (f : A → B) (g : A → C) (f' : A' → B') (g' : A' → C') where

  module R = Rec.Product {Z = Z} f g f' g'

  record Comparison (d e : R.Data) : Type₀ where
    private
      module D = R.Data d
      module E = R.Data e
    field
      ll : (b : B) (b' : B') → D.ll b b' ≡ E.ll b b'
      lr : (b : B) (c' : C') → D.lr b c' ≡ E.lr b c'
      rl : (c : C) (b' : B') → D.rl c b' ≡ E.rl c b'
      rr : (c : C) (c' : C') → D.rr c c' ≡ E.rr c c'
      vl : (b : B) (a' : A') →
        PathP (λ k → ll b (f' a') k ≡ lr b (g' a') k)
          (D.vl b a') (E.vl b a')
      vr : (c : C) (a' : A') →
        PathP (λ k → rl c (f' a') k ≡ rr c (g' a') k)
          (D.vr c a') (E.vr c a')
      hl : (a : A) (b' : B') →
        PathP (λ k → ll (f a) b' k ≡ rl (g a) b' k)
          (D.hl a b') (E.hl a b')
      hr : (a : A) (c' : C') →
        PathP (λ k → lr (f a) c' k ≡ rr (g a) c' k)
          (D.hr a c') (E.hr a c')
      mixed : (a : A) (a' : A') →
        PathP (λ k →
          PathP (λ i → hl a (f' a') k i ≡ hr a (g' a') k i)
            (vl (f a) a' k) (vr (g a) a' k))
          (D.mixed a a') (E.mixed a a')

  comparison-path : {d e : R.Data} → Comparison d e → d ≡ e
  comparison-path h k = record
    { ll = λ b b' → Comparison.ll h b b' k
    ; lr = λ b c' → Comparison.lr h b c' k
    ; rl = λ c b' → Comparison.rl h c b' k
    ; rr = λ c c' → Comparison.rr h c c' k
    ; vl = λ b a' → Comparison.vl h b a' k
    ; vr = λ c a' → Comparison.vr h c a' k
    ; hl = λ a b' → Comparison.hl h a b' k
    ; hr = λ a c' → Comparison.hr h a c' k
    ; mixed = λ a a' → Comparison.mixed h a a' k
    }

  path-comparison : {d e : R.Data} → d ≡ e → Comparison d e
  path-comparison p = record
    { ll = λ b b' k → R.Data.ll (p k) b b'
    ; lr = λ b c' k → R.Data.lr (p k) b c'
    ; rl = λ c b' k → R.Data.rl (p k) c b'
    ; rr = λ c c' k → R.Data.rr (p k) c c'
    ; vl = λ b a' k → R.Data.vl (p k) b a'
    ; vr = λ c a' k → R.Data.vr (p k) c a'
    ; hl = λ a b' k → R.Data.hl (p k) a b'
    ; hr = λ a c' k → R.Data.hr (p k) a c'
    ; mixed = λ a a' k → R.Data.mixed (p k) a a'
    }

  comparison-iso : (d e : R.Data) → Iso (Comparison d e) (d ≡ e)
  Iso.fun (comparison-iso d e) = comparison-path
  Iso.inv (comparison-iso d e) = path-comparison
  Iso.sec (comparison-iso d e) p = refl
  Iso.ret (comparison-iso d e) h = refl

  whole-comparison : {d e : R.Data} → Comparison d e →
    (p : R.P) (q : R.Q) → R.realize d p q ≡ R.realize e p q
  whole-comparison h p q k = R.realize (comparison-path h k) p q

  mixed-computation : {d e : R.Data} (h : Comparison d e)
    (a : A) (a' : A') (k i j : I) →
    whole-comparison h (push a i) (push a' j) k ≡ Comparison.mixed h a a' k i j
  mixed-computation h a a' k i j = refl
