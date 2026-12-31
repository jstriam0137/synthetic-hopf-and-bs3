{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCubicExtension where

-- The two reduced summands over ΩS¹⁹ are represented by the leading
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
open import SeventhCubicInvariant using (Pairs; James)
open import SeventhCubicSmash using (module Target)
import SyntheticGeometry.Cellular.HomotopyDimension as D
import WedgeColumns
import WordDiagonal

X = S₊∙ 6
Y = S₊∙ 12
Ix = X ⋁ Y
U = typ (Ω (S₊∙ 7))
V = Target.V

dimension : D.Dimension ℓ-zero 12 Ix
dimension = D.pushout 11 (λ _ → pt X) (λ _ → pt Y)
  (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken D.unit)))))))))))
  (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.sphere 6))))))) (D.sphere 12)

private
  left : S₊ 7 → Bouquet Ix
  left north = base
  left south = base
  left (merid x i) = loop (inl x) i

  right : S₊ 13 → Bouquet Ix
  right north = base
  right south = base
  right (merid y i) = loop (inr y) i

word : Pairs → U → Loop Ix
word p w = (cong left w ∙ cong right (fst p w)) ∙ loop (inl (pt X))

module First = WordDiagonal.On 4 (isConnectedFunSubtr 8 4 _ (isConnectedσ 5 {A = X} (sphereConnected 6)))
module Second = WordDiagonal.On 10 (isConnectedFunSubtr 14 10 _ (isConnectedσ 11 {A = Y} (sphereConnected 12)))

module On (p : Pairs) (h : James) (A : AbGroup ℓ-zero) where
  private module B = For (word p) (fst h)
  module C = B.On A
  module J = First A
  private module F = Second A
  module At (n : ℕ) where
    private module W = WedgeColumns.On V X Y A n
    module R = Read A n {Ix}
    module E = J.Range.R.E.Extend A n
    module G = F.Range.R.E.Extend A n
    private module K = J.E.Constant n
    private
      e = R.e
      collapse₆ : (a : R.Y) (x : S₊ 7) → E.read (λ _ → a) x ≡ pt R.Z
      collapse₆ a north = refl
      collapse₆ a south = sym (Iso.fun e a)
      collapse₆ a (merid x i) j = Iso.fun e a (i ∧ ~ j)
      collapse₁₂ : (a : R.Y) (x : S₊ 13) → G.read (λ _ → a) x ≡ pt R.Z
      collapse₁₂ a north = refl
      collapse₁₂ a south = sym (Iso.fun e a)
      collapse₁₂ a (merid x i) j = Iso.fun e a (i ∧ ~ j)

      read₆ : (u : Ix → R.Y) → (λ a → R.interpret u (left a)) ≡ E.read (λ x → u (inl x))
      read₆ u = funExt λ { north → refl ; south → refl ; (merid x i) → refl }
      read₁₂ : (u : Ix → R.Y) → (λ a → R.interpret u (right a)) ≡ G.read (λ x → u (inr x))
      read₁₂ u = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

      read : (u : Ix → R.Y) (w : U) → cong (R.interpret u) (word p w) ≡
        (cong (E.read (λ x → u (inl x))) w ∙ cong (G.read (λ x → u (inr x))) (fst p w)) ∙
          Iso.fun e (u (inl (pt X)))
      read u w = cong-∙ (R.interpret u) (cong left w ∙ cong right (fst p w)) (loop (inl (pt X)))
        ∙ cong (_∙ Iso.fun e (u (inl (pt X)))) (cong-∙ (R.interpret u) (cong left w) (cong right (fst p w))
          ∙ cong₂ _∙_ (cong (λ f → cong f w) (read₆ u)) (cong (λ f → cong f (fst p w)) (read₁₂ u)))

    abstract
      first : (t : V → S₊ 6 → R.Y) (w : U) →
        B.compare A n (W.first t) w ≡ E.extend (t (fst h w)) w
      first t w = cong (Iso.inv e) (read (W.first t (fst h w)) w
        ∙ cong (_∙ Iso.fun e (f (pt X))) (cong (a ∙_)
          (λ i j → collapse₁₂ (f (pt X)) (fst p w j) i) ∙ sym (rUnit a)))
        where
        f : S₊ 6 → R.Y
        f = t (fst h w)
        a : typ (Ω R.Z)
        a = cong (E.read f) w

      second : (t : V → S₊ 12 → R.Y) (w : U) →
        B.compare A n (W.second t) w ≡ G.extend (t (fst h w)) (fst p w)
      second t w = cong (Iso.inv e) (read (W.second t (fst h w)) w
        ∙ cong (_∙ Iso.fun e (f (pt Y))) (cong (_∙ a)
          (λ i j → collapse₆ (f (pt Y)) (w j) i) ∙ sym (lUnit a)))
        where
        f : S₊ 12 → R.Y
        f = t (fst h w)
        a : typ (Ω R.Z)
        a = cong (G.read f) (fst p w)

      constant : (t : V → R.Y) (w : U) → B.compare A n (λ v _ → t v) w ≡ t (fst h w)
      constant t w = first (λ v _ → t v) w ∙ K.constant (t (fst h w)) w
