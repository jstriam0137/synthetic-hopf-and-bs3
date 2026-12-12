{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossDiagonal where

-- CP⁴ adds a fourth join edge to CP³ in each fiber over BT.
-- Over that edge we use only constancy of the marked row.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Susp using (Susp)
import Cubical.HITs.Join as Jn
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import StemSeven.ProjectiveExtension using (module CP)
open import TorusSmallRestriction using (BT)
open import CrossLow using (Q∙)
open import CrossPower using (Loops; induced)
import CrossOver

T = typ BT
o = pt BT

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) (c : isConnected 2 (typ P)) where
  module C = CrossOver.On P e c

  module At (t : T → typ P) (base : t o ≡ pt P)
    (over : (u : CP.HP 3) → C.HT (t (fst u)) (t (fst u))) where
    HS HT : T → Type ℓ
    HS x = C.HS (t x) (t x)
    HT x = C.HT (t x) (t x)

    Maps : T → Type ℓ
    Maps x = Susp (HS x) → Loops (HT x)

    marked : HS o ≃ HT o
    marked = C.comparison (t o) (t o) (over (pt (CP.HP∙ 3)))

    Result : ℕ → Type ℓ
    Result n = Σ[ g ∈ ((u : CP.HP 4) → Maps (fst u)) ]
      g (pt (CP.HP∙ 4)) ≡ induced n (fst marked)

    module Build (n : ℕ) (h : C.Constant n (pt P)) where
      row : (x : T) → CP.coordinates 3 x → Maps x
      row x a = induced n (C.section (t x) (t x) (over (x , a)))

      tip : (x : T) → o ≡ x → Maps x
      tip x q = subst Maps q (row o (CP.coordinate-point 3))

      private
        edge : (x : T) (q : o ≡ x) (a : CP.coordinates 3 x) → row x a ≡ tip x q
        edge x = J (λ u r → (a : CP.coordinates 3 u) → row u a ≡ tip u r) (λ a →
          subst (C.Constant n) (sym base) h (over (o , a)) (over (pt (CP.HP∙ 3)))
          ∙ sym (substRefl {B = Maps} _))

      section : (u : CP.HP 4) → Maps (fst u)
      section (x , Jn.inl a) = row x a
      section (x , Jn.inr q) = tip x q
      section (x , Jn.push a q i) = edge x q a i

      result : Result n
      result = section , refl
