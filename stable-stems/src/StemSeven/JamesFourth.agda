{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesFourth where

-- Every element of π₁₁(S⁷) is a triple suspension from π₈(S⁴).
-- The first step lies outside the Freudenthal surjection range.
-- The connecting map into the rim of J₂(S⁴) vanishes because the
-- rim maps to the Whitehead square, of nonzero Hopf invariant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import HopfKernel.AttachmentKernel using (post-surjective)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant)
import HopfKernel.Brunerie as B
import StemSeven.JamesStage as J

module W = B.Quaternionic
module M = J.At 2
module R = M.InDegree 7

private
  pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ M.X) (idfun∙ M.X)

  -- Same comparison as the critical suspension kernel, now used one
  -- degree above the integral column.
  fold-to-pre : (x : join (S₊ 3) (S₊ 3))
    → fold⋁ (M.J₂.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  rim = π'∘∙Hom 6 M.rim
  inc = M.Q.fib→A 6
  column = compGroupHom rim inc
  gen : π' 7 (S₊∙ 7)
  gen = ST.∣ idfun∙ _ ∣₂
  H = GroupHom-HopfInvariant-π' 2
  invariant = compGroupHom column H

  abstract
    gen-to-square : fst column gen ≡ W.square
    gen-to-square =
      cong (fst inc) (cong ST.∣_∣₂ (∘∙-idˡ M.rim))
      ∙ cong ST.∣_∣₂ (ΣPathP (funExt (λ a → fold-to-pre (sphere→Join 3 3 a)) , refl))

    column-injective : isInjective column
    column-injective x null = p ∙ cong (_ℤ[ π'Gr 6 (S₊∙ 7) ]· gen)
      (·rCancel (fst invariant gen) k (pos 0)
        (ℤ·≡· k (fst invariant gen) ∙ sym (homPresℤ· invariant gen k)
          ∙ cong (fst invariant) (sym p)
          ∙ cong (fst H) null ∙ IsGroupHom.pres1 (snd H))
        (λ zero → snotz (sym whitehead-invariant
          ∙ cong abs (sym (cong (fst H) gen-to-square) ∙ zero))))
      where
      k : ℤ
      k = fst (πₙ'Sⁿ-gen-by-idfun 6 x)
      p : x ≡ (k ℤ[ π'Gr 6 (S₊∙ 7) ]· gen)
      p = snd (πₙ'Sⁿ-gen-by-idfun 6 x)

    inc-injective : isInjective inc
    inc-injective x null = PT.rec (ST.squash₂ _ _)
      (λ { (y , p) → sym p ∙ cong (fst rim)
        (column-injective y (cong (fst inc) p ∙ null)) ∙ IsGroupHom.pres1 (snd rim) })
      (post-surjective 6 M.rim (isConnectedFunSubtr 8 2 _ M.rim-connected) x)

    bottom-onto : isSurjective (M.Q.A→B 7)
    bottom-onto x = M.Q.Ker-B→fib⊂Im-A→B 6 x
      (inc-injective _ (M.Q.Im-B→fib⊂Ker-fib→A 6 _ PT.∣ x , refl ∣₁))

E₄ = suspMapπ'Hom {A = S₊∙ 4} 7
E₅ = suspMapπ'Hom {A = S₊∙ 5} 8
E₆ = suspMapπ'Hom {A = S₊∙ 6} 9

triple : GroupHom (π'Gr 7 (S₊∙ 4)) (π'Gr 10 (S₊∙ 7))
triple = compGroupHom E₄ (compGroupHom E₅ E₆)

abstract
  first-onto : isSurjective E₄
  first-onto y = PT.rec PT.squash₁
    (λ { (x , p) → PT.map (λ { (z , q) → z ,
      sym (R.realize-bottom z) ∙ cong (fst R.realize) q ∙ p }) (bottom-onto x) })
    (R.onto (3 , refl) y)

  triple-onto : isSurjective triple
  triple-onto = compSurjective E₄ (compGroupHom E₅ E₆) first-onto
    (compSurjective E₅ E₆
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
        PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
          (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 8 4) f))
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
        PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
          (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 9 5) f)))
