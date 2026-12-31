{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourthMixed where

-- If P¹P⁴ is even on integral classes of degree ten, P¹ must
-- annihilate the five-term Cartan expression on (CP³)⁵.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
import OddComplexProduct

private module FourthMixedDifference where
  -- Passing to the odd part removes any quadratic ambiguity in P⁴.
  -- On CP³ the odd part is fixed by the five spherical restrictions.

  open import Cubical.Foundations.Equiv using (fiber)
  open import Cubical.Foundations.GroupoidLaws using (rCancel; symDistr)
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Empty as Empty using ()
  open import Cubical.ZCohomology.GroupStructure using (-ₖ_; -ₖ^2; _+ₖ_; 0ₖ)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (-Distₗ)
  import SyntheticGeometry.Cellular.HomotopyDimension as Dim
  open import StemSeven.CartanKernel using (s; conn)
  open import OddComplexTop using (V; L; ι; line-dim)
  open import OddComplexProduct using (Slots; flip) renaming (line to on-line)
  open import CubeCupProduct using (K; cube)
  open import FourthMixedColumns hiding (sign)

  module At (B : Pointed₀) (c : isConnected 27 (typ (Ω B))) (l : isOfHLevel 28 (typ (Ω B)))
    (e : (p : typ (Ω B)) → p ∙ (p ∙ p) ≡ refl)
    (φ : coHomK 10 → typ (Ω B)) (red : coHomK 26 → typ (Ω B))
    (test : (u : S₊ 2) (v : coHomK 8) → φ (s u ⌣ₖ v) ≡ red (s u ⌣ₖ (cube v +ₖ cube v))) where
    module A = OddComplexProduct.In B c l
    Y = typ (Ω B)
    D : coHomK 10 → coHomK 26 → Y
    D x y = φ x ∙ sym (red y)
    delta : coHomK 10 → coHomK 26 → Y
    delta x y = D x y ∙ sym (D (-ₖ x) (-ₖ y))
    F : K → K → K → K → K → Y
    F a b c d e = delta (product a b c d e) (terms a b c d e)
    g : Slots 5 → Y
    g (a , b , c , d , e , _) = F (fst a) (fst b) (fst c) (fst d) (fst e)
    private
      abstract
        odd : (x : coHomK 10) (y : coHomK 26) → delta (-ₖ x) (-ₖ y) ≡ sym (delta x y)
        odd x y = cong (λ z → D (-ₖ x) (-ₖ y) ∙ sym z) (cong₂ D (-ₖ^2 x) (-ₖ^2 y))
          ∙ sym (symDistr _ _)

        sign : (a b c d e : K) → F (-ₖ a) b c d e ≡ sym (F a b c d e)
        sign a b c d e = cong₂ delta (sym (-Distₗ 2 8 a (b ⌣ₖ c ⌣ₖ d ⌣ₖ e))) (negate a b c d e)
          ∙ odd (product a b c d e) (terms a b c d e)

        move : (a b c d e : K) → F a b c d e ≡ F b c d e a
        move a b c d e = cong₂ delta (cycle a b c d e) (cycle-terms a b c d e)

        shifts : A.Odd 5 g
        shifts (0 , _) (a , b , c , d , e , _) = sign (fst a) (fst b) (fst c) (fst d) (fst e)
        shifts (1 , _) (a , b , c , d , e , _) = move (fst a) (-ₖ fst b) (fst c) (fst d) (fst e)
          ∙ sign (fst b) (fst c) (fst d) (fst e) (fst a)
          ∙ cong sym (sym (move (fst a) (fst b) (fst c) (fst d) (fst e)))
        shifts (2 , _) (a , b , c , d , e , _) = move (fst a) (fst b) (-ₖ fst c) (fst d) (fst e)
          ∙ move (fst b) (-ₖ fst c) (fst d) (fst e) (fst a)
          ∙ sign (fst c) (fst d) (fst e) (fst a) (fst b)
          ∙ cong sym (sym (move (fst b) (fst c) (fst d) (fst e) (fst a)))
          ∙ cong sym (sym (move (fst a) (fst b) (fst c) (fst d) (fst e)))
        shifts (3 , _) (a , b , c , d , e , _) = move (fst a) (fst b) (fst c) (-ₖ fst d) (fst e)
          ∙ move (fst b) (fst c) (-ₖ fst d) (fst e) (fst a)
          ∙ move (fst c) (-ₖ fst d) (fst e) (fst a) (fst b)
          ∙ sign (fst d) (fst e) (fst a) (fst b) (fst c)
          ∙ cong sym (sym (move (fst c) (fst d) (fst e) (fst a) (fst b)))
          ∙ cong sym (sym (move (fst b) (fst c) (fst d) (fst e) (fst a)))
          ∙ cong sym (sym (move (fst a) (fst b) (fst c) (fst d) (fst e)))
        shifts (4 , _) (a , b , c , d , e , _) = move (fst a) (fst b) (fst c) (fst d) (-ₖ fst e)
          ∙ move (fst b) (fst c) (fst d) (-ₖ fst e) (fst a)
          ∙ move (fst c) (fst d) (-ₖ fst e) (fst a) (fst b)
          ∙ move (fst d) (-ₖ fst e) (fst a) (fst b) (fst c)
          ∙ sign (fst e) (fst a) (fst b) (fst c) (fst d)
          ∙ cong sym (sym (move (fst d) (fst e) (fst a) (fst b) (fst c)))
          ∙ cong sym (sym (move (fst c) (fst d) (fst e) (fst a) (fst b)))
          ∙ cong sym (sym (move (fst b) (fst c) (fst d) (fst e) (fst a)))
          ∙ cong sym (sym (move (fst a) (fst b) (fst c) (fst d) (fst e)))
        shifts ((suc (suc (suc (suc (suc _))))) , v) _ = Empty.rec v

        zero : (a b c d e : K) → cube a ≡ 0ₖ 6 → fiber s a →
          D (product a b c d e) (terms a b c d e) ≡ refl
        zero a b c d e t (z , p) =
          cong₂ _∙_ (cong (λ u → φ (u ⌣ₖ b ⌣ₖ c ⌣ₖ d ⌣ₖ e)) (sym p)
             ∙ test z (b ⌣ₖ c ⌣ₖ d ⌣ₖ e) ∙ cong (λ u → red (row u b c d e)) p)
            (cong (λ u → sym (red u)) (line a b c d e t)) ∙ rCancel _

        first : T.∥ ((v : L) (b c d e : K) → F (fst v) b c d e ≡ refl) ∥₁
        first = T.map2 solve (small fst) (small (λ v → -ₖ fst v))
          where
          Test : (L → K) → Type₀
          Test u = (v : L) → Σ[ p ∈ (cube (u v) ≡ 0ₖ 6) ] fiber s (u v)
          small : (u : L → K) → T.∥ Test u ∥₁
          small u = T.map2 (λ p h v → p v , h v)
            (line-dim (λ v → cube (u v) ≡ 0ₖ 6) λ v →
              isConnectedSubtr 3 3 (isConnectedPath 6 (isConnectedKn 5) _ _))
            (line-dim (λ v → fiber s (u v)) λ v → isConnectedSubtr 3 1 (conn (u v)))
          solve : Test fst → Test (λ v → -ₖ fst v) → (v : L) (b c d e : K) → F (fst v) b c d e ≡ refl
          solve u w v b c d e = cong₂ (λ (x y : Y) → x ∙ sym y)
            (zero (fst v) b c d e (fst (u v)) (snd (u v)))
            (cong₂ D (-Distₗ 2 8 (fst v) (b ⌣ₖ c ⌣ₖ d ⌣ₖ e)) (sym (negate (fst v) b c d e))
              ∙ zero (-ₖ fst v) b c d e (fst (w v)) (snd (w v))) ∙ rCancel (refl {x = pt B})

        lines : ((v : L) (b c d e : K) → F (fst v) b c d e ≡ refl) →
          (i : Fin 5) (v : L) (x : Slots 4) → g (on-line 4 i v x) ≡ refl
        lines r (0 , _) v (a , b , c , d , _) = r v (fst a) (fst b) (fst c) (fst d)
        lines r (1 , _) v (a , b , c , d , _) = move (fst a) (fst v) (fst b) (fst c) (fst d)
          ∙ r v (fst b) (fst c) (fst d) (fst a)
        lines r (2 , _) v (a , b , c , d , _) = move (fst a) (fst b) (fst v) (fst c) (fst d)
          ∙ move (fst b) (fst v) (fst c) (fst d) (fst a)
          ∙ r v (fst c) (fst d) (fst a) (fst b)
        lines r (3 , _) v (a , b , c , d , _) = move (fst a) (fst b) (fst c) (fst v) (fst d)
          ∙ move (fst b) (fst c) (fst v) (fst d) (fst a)
          ∙ move (fst c) (fst v) (fst d) (fst a) (fst b)
          ∙ r v (fst d) (fst a) (fst b) (fst c)
        lines r (4 , _) v (a , b , c , d , _) = move (fst a) (fst b) (fst c) (fst d) (fst v)
          ∙ move (fst b) (fst c) (fst d) (fst v) (fst a)
          ∙ move (fst c) (fst d) (fst v) (fst a) (fst b)
          ∙ move (fst d) (fst v) (fst a) (fst b) (fst c)
          ∙ r v (fst a) (fst b) (fst c) (fst d)
        lines r (suc (suc (suc (suc (suc _)))) , v) _ _ = Empty.rec v

    abstract
      vanishes : T.∥ ((x : Slots 5) → g x ≡ refl) ∥₁
      vanishes = T.rec T.squash₁ (λ p → A.vanishes e g shifts (lines p)) first

open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; -ₖ_)
open import StemSeven.CartanKernel using (s)
open import StemSeven.ReducedPower using (ThreeLaw)
open import StemSeven.SphericalCartan using (compare)
open import HighFirstPower using (Z; W)
open import ReducedFourthPower using (operation; value; cube; V; module R)
open import TernaryCoefficientTower using (module Coeff)
open import TernaryCartan using (module C)
open import FourthMixedColumns using (terms; product)
import TernaryAdemComposite

import TernaryMixedReadout
import OddComplexTop
import SyntheticGeometry.Cellular.HomotopyDimension

private
  abstract
    connected : isConnected 27 (typ V)
    connected = isConnectedPath 27 R.connected _ _

    sphere : (u : S₊ 2) (v : coHomK 8) →
      fst operation (s u ⌣ₖ v) ≡ fst R.primary (s u ⌣ₖ (cube v +ₖ cube v))
    sphere u v = compare 1 7 23 V operation R.primary v (cube v +ₖ cube v)
      (value v ∙ cong (λ z → fst z (cube v +ₖ cube v)) (sym R.two)) u
  module A = FourthMixedDifference.At R.Y connected (Coeff.level R.A.next) R.A.exponent
    (fst operation) (fst R.primary) sphere

module At (h : ThreeLaw) where
  private module U = TernaryAdemComposite.At h
  module F = TernaryMixedReadout.On R.Y W connected (Coeff.level C.next) C.exponent
    U.A.power R.primary R.A.D.add
  open F public using (op; plus)
  Even : Type₀
  Even = (x : coHomK 10) → fst U.composite x ≡ fst U.composite (-ₖ x)

  abstract
    forced : Even → {D : Type₀} → SyntheticGeometry.Cellular.HomotopyDimension.Dimension ℓ-zero 6 D →
      (u : D → coHomK 2) → T.∥ ((a b c d e : D) → op (terms (u a) (u b) (u c) (u d) (u e)) ≡ refl) ∥₁
    forced p {D} d u = T.map2 solve (OddComplexTop.classify d u) A.vanishes
      where
      solve : (Σ[ v ∈ (D → OddComplexTop.V) ] ((x : D) → fst (v x) ≡ u x)) →
        ((x : OddComplexProduct.Slots 5) → A.g x ≡ refl) → (a b c d e : D) →
        op (terms (u a) (u b) (u c) (u d) (u e)) ≡ refl
      solve (v , t) z a b c d e = cong op (λ i →
        terms (t a (~ i)) (t b (~ i)) (t c (~ i)) (t d (~ i)) (t e (~ i)))
        ∙ F.zero (fst operation x) (fst operation (-ₖ x)) y (p x)
          (z (v a , v b , v c , v d , v e , tt))
        where
        x : coHomK 10
        x = product (fst (v a)) (fst (v b)) (fst (v c)) (fst (v d)) (fst (v e))
        y : coHomK 26
        y = terms (fst (v a)) (fst (v b)) (fst (v c)) (fst (v d)) (fst (v e))
