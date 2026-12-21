{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreJoin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)

-- The only possible obstruction over the eight-cell is represented
-- on S⁷ * S¹⁰. Killing that sphere makes the family constant.
open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (compIso)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import JamesPair
import FibreVariation as Variation

module Join {F : Type₀} (w : typ JamesPair.W → F) (cw : isConnectedFun 13 w)
    (B : Pointed₀) (r : S₊ 7 → F → typ (Ω B)) where
  v : S₊ 10 → F
  v y = w (P.inr y)
  J₀ = J.join (S₊ 7) (S₊ 10)
  word : J₀ → typ B
  word (J.inl _) = pt B
  word (J.inr _) = pt B
  word (J.push x y i) = r x (v y) i
  sphere = IsoSphereJoin 7 10
  letter : S₊ 18 → typ B
  letter = word ∘ Iso.inv sphere

  module Read {Y : Type₀} (k : typ B → Y) (c : isConnected 18 Y) (h : isOfHLevel 20 Y) where
    D : Pointed₀
    D = Y , k (pt B)
    open Variation.Family 7 D
    a : S₊ 7 → F → typ L
    a x y = cong k (r x y)
    module V = At a

    private
      e = compIso (ΩfunExtIso S D) (invIso (IsoΩSphereMap {A = L} 7))
      cL = isConnectedPath 17 c (pt D) (pt D)
      cK : isConnected 10 (typ K)
      cK = isConnectedRetractFromIso 10 e
        (isConnectedPath 10 (isConnectedPath 11 (isConnectedPath 12
          (isConnectedPath 13 (isConnectedPath 14 (isConnectedPath 15
            (isConnectedPath 16 cL _ _) _ _) _ _) _ _) _ _) _ _) _ _)
      hK : isOfHLevel 12 (typ K)
      hK = isOfHLevelRetractFromIso 12 e
        (isOfHLevelPath' 12 (isOfHLevelPath' 13 (isOfHLevelPath' 14
          (isOfHLevelPath' 15 (isOfHLevelPath' 16 (isOfHLevelPath' 17
            (isOfHLevelPath' 18 (isOfHLevelPath' 19 h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _)

      module Fill (z : Y) (p : k ∘ word ≡ (λ _ → z)) where
        l : S₊ 7 → pt D ≡ z
        l x = funExt⁻ p (J.inl x)
        b : S₊ 10 → pt D ≡ z
        b y = funExt⁻ p (J.inr y)
        abstract
          square : (x : S₊ 7) (y : S₊ 10) → a x (v y) ∙ b y ≡ l x
          square x y = Square→compPath (λ i j → p j (J.push x y i)) ∙ sym (rUnit _)

          right : T.∥ ((y : S₊ 10) → V.normal (v y) ≡ refl) ∥₁
          right = T.map build (Dim.sphere 7 (λ x → l x ≡ l (pt S)) (λ x →
            isConnectedSubtr 8 8 (isConnectedPath 16 (isConnectedPath 17 c _ _) _ _)))
            where
            build : ((x : S₊ 7) → l x ≡ l (pt S)) → (y : S₊ 10) → V.normal (v y) ≡ refl
            build t y = cong (Iso.inv (ΩfunExtIso S D))
              (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
                cong (sym (V.u (v y)) ∙_) (sym (compPathr-cancel (sym (b y)) (a x (v y)))
                  ∙ cong (_∙ sym (b y)) (square x y ∙ t x ∙ sym (square (pt S) y))
                  ∙ compPathr-cancel (sym (b y)) (V.u (v y))) ∙ lCancel _))

      abstract
        both : ((y : S₊ 10) → V.normal (v y) ≡ refl) → Null (V.normal ∘ w)
        both b = T.rec T.squash₁ (λ l → Tr.rec T.squash₁
          (λ t → T.∣ refl , funExt (combine l t) ∣₁)
          (fst (isConnectedPathP 1 {A = λ i → V.normal (w (P.push tt i)) ≡ refl}
            (isConnectedPath 2 (isConnectedSubtr 3 7 cK) _ _) (l (ptSn 7)) (b (ptSn 10)))))
          (Dim.sphere 7 (λ x → V.normal (w (P.inl x)) ≡ refl)
            (λ x → isConnectedSubtr 8 1 (isConnectedPath 9 cK _ _)))
          where
          combine : (l : (x : S₊ 7) → V.normal (w (P.inl x)) ≡ refl) →
            PathP (λ i → V.normal (w (P.push tt i)) ≡ refl) (l (ptSn 7)) (b (ptSn 10)) →
            (x : typ JamesPair.W) → V.normal (w x) ≡ refl
          combine l t (P.inl x) = l x
          combine l t (P.inr x) = b x
          combine l t (P.push _ i) = t i

        recover-all : Null V.normal → Null a
        recover-all = T.rec T.squash₁ (λ { (z , p) → Tr.rec T.squash₁ (λ t →
          T.∣ V.u , funExt (λ x → funExt λ y → V.recover y x
            ∙ cong (V.u y ∙_) (cong (ev x) (funExt⁻ p y ∙ t)) ∙ sym (rUnit _)) ∣₁)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 8 cK) z refl)) })

    abstract
      quiet : Null (k ∘ letter) → Null a
      quiet blank = recover-all (Variation.along 11 w (isConnectedFunSubtr 11 2 _ cw) hK V.normal
        (T.rec T.squash₁ (λ { (z , p) → T.rec T.squash₁ both
          (Fill.right z (funExt λ u → cong (k ∘ word) (sym (Iso.ret sphere u))
            ∙ funExt⁻ p (Iso.fun sphere u))) }) blank))
