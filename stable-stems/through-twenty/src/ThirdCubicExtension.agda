{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicExtension where

-- The two reduced summands over ΩS⁷ are represented by the leading
-- letter and the leading pair. Constant families use the common vertex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Bouquet.Base
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Wedge.Base using (_⋁_)
open import Cubical.HITs.Pushout.Base using (inl; inr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFunSubtr)
open import GeneratedColumns using (Loop; module Read; module For)
open import ThirdCubicInvariant using (Pairs; James; module Target)
import SyntheticGeometry.Cellular.HomotopyDimension as D
import WedgeColumns
import WordDiagonal

X = S₊∙ 2
Y = S₊∙ 4
Ix = X ⋁ Y
U = typ (Ω (S₊∙ 3))
V = Target.V

dimension : D.Dimension ℓ-zero 4 Ix
dimension = D.pushout 3 (λ _ → pt X) (λ _ → pt Y)
  (D.weaken (D.weaken (D.weaken D.unit)))
  (D.weaken (D.weaken (D.sphere 2))) (D.sphere 4)

private
  left : S₊ 3 → Bouquet Ix
  left north = base
  left south = base
  left (merid x i) = loop (inl x) i

  right : S₊ 5 → Bouquet Ix
  right north = base
  right south = base
  right (merid y i) = loop (inr y) i

word : Pairs → U → Loop Ix
word p w = (cong left w ∙ cong right (fst p w)) ∙ loop (inl (pt X))

module First = WordDiagonal.On 0 (isConnectedσ 1 {A = X} (sphereConnected 2))
module Second = WordDiagonal.On 2 (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = Y} (sphereConnected 4)))

module On (p : Pairs) (h : James) (A : AbGroup ℓ-zero) where
  module B = For (word p) (fst h)
  module C = B.On A
  module J = First A
  module F = Second A
  module At (n : ℕ) where
    private module W = WedgeColumns.On V X Y A n
    module R = Read A n {Ix}
    module E = J.Range.R.E.Extend A n
    module G = F.Range.R.E.Extend A n
    private module K = J.E.Constant n
    private
      e = R.e
      collapse₂ : (a : R.Y) (x : S₊ 3) → E.read (λ _ → a) x ≡ pt R.Z
      collapse₂ a north = refl
      collapse₂ a south = sym (Iso.fun e a)
      collapse₂ a (merid x i) j = Iso.fun e a (i ∧ ~ j)
      collapse₄ : (a : R.Y) (x : S₊ 5) → G.read (λ _ → a) x ≡ pt R.Z
      collapse₄ a north = refl
      collapse₄ a south = sym (Iso.fun e a)
      collapse₄ a (merid x i) j = Iso.fun e a (i ∧ ~ j)

      read₂ : (u : Ix → R.Y) → (λ a → R.interpret u (left a)) ≡ E.read (λ x → u (inl x))
      read₂ u = funExt λ { north → refl ; south → refl ; (merid x i) → refl }
      read₄ : (u : Ix → R.Y) → (λ a → R.interpret u (right a)) ≡ G.read (λ x → u (inr x))
      read₄ u = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

      read : (u : Ix → R.Y) (w : U) → cong (R.interpret u) (word p w) ≡
        (cong (E.read (λ x → u (inl x))) w ∙ cong (G.read (λ x → u (inr x))) (fst p w)) ∙
          Iso.fun e (u (inl (pt X)))
      read u w = cong-∙ (R.interpret u) (cong left w ∙ cong right (fst p w)) (loop (inl (pt X)))
        ∙ cong (_∙ Iso.fun e (u (inl (pt X)))) (cong-∙ (R.interpret u) (cong left w) (cong right (fst p w))
          ∙ cong₂ _∙_ (cong (λ f → cong f w) (read₂ u)) (cong (λ f → cong f (fst p w)) (read₄ u)))

    abstract
      first : (t : V → S₊ 2 → R.Y) (w : U) →
        B.compare A n (W.first t) w ≡ E.extend (t (fst h w)) w
      first t w = cong (Iso.inv e) (read (W.first t (fst h w)) w
        ∙ cong (_∙ Iso.fun e (f (pt X))) (cong (a ∙_)
          (λ i j → collapse₄ (f (pt X)) (fst p w j) i) ∙ sym (rUnit a)))
        where
        f : S₊ 2 → R.Y
        f = t (fst h w)
        a : typ (Ω R.Z)
        a = cong (E.read f) w

      second : (t : V → S₊ 4 → R.Y) (w : U) →
        B.compare A n (W.second t) w ≡ G.extend (t (fst h w)) (fst p w)
      second t w = cong (Iso.inv e) (read (W.second t (fst h w)) w
        ∙ cong (_∙ Iso.fun e (f (pt Y))) (cong (_∙ a)
          (λ i j → collapse₂ (f (pt Y)) (w j) i) ∙ sym (lUnit a)))
        where
        f : S₊ 4 → R.Y
        f = t (fst h w)
        a : typ (Ω R.Z)
        a = cong (G.read f) (fst p w)

      constant : (t : V → R.Y) (w : U) → B.compare A n (λ v _ → t v) w ≡ t (fst h w)
      constant t w = first (λ v _ → t v) w ∙ K.constant (t (fst h w)) w
