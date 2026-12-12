{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixRimInjection where

-- The rim of J₂(S⁶) has infinite order and Hopf invariant ±2.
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
open Squares.Six using (whitehead-invariant)
import HopfKernel.Brunerie as B
import StemSeven.JamesStage as J

module W = B.Critical 4
module M = J.At 4
open import StemSeven.LowerRims using (module D)

H = GroupHom-HopfInvariant-π' 4
G = π'Gr 10 (S₊∙ 11)
gen : fst G
gen = ST.∣ idfun∙ _ ∣₂
x = fst D.column gen

private
  pre = [_∣_]-pre {n = 5} {m = 5} (idfun∙ M.X) (idfun∙ M.X)

  -- Same comparison as the critical suspension kernel, now used one
  -- degree above the integral column.
  fold-to-pre : (x : join (S₊ 5) (S₊ 5))
    → fold⋁ (M.J₂.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  inc = M.Q.fib→A 10
  invariant = compGroupHom D.column H

  abstract
    gen-to-square : x ≡ W.square
    gen-to-square =
      cong (fst inc) (cong ST.∣_∣₂ (∘∙-idˡ M.rim))
      ∙ cong ST.∣_∣₂ (ΣPathP (funExt (λ a → fold-to-pre (sphere→Join 5 5 a)) , refl))

abstract
    column-injective : isInjective D.column
    column-injective x null = p ∙ cong (_ℤ[ G ]· gen)
      (·rCancel (fst invariant gen) k (pos 0)
        (ℤ·≡· k (fst invariant gen) ∙ sym (homPresℤ· invariant gen k)
          ∙ cong (fst invariant) (sym p)
          ∙ cong (fst H) null ∙ IsGroupHom.pres1 (snd H))
        (λ zero → snotz (sym whitehead-invariant
          ∙ cong abs (sym (cong (fst H) gen-to-square) ∙ zero))))
      where
      k : ℤ
      k = fst (πₙ'Sⁿ-gen-by-idfun 10 x)
      p : x ≡ (k ℤ[ G ]· gen)
      p = snd (πₙ'Sⁿ-gen-by-idfun 10 x)


    absolute : abs (fst H x) ≡ 2
    absolute = cong abs (cong (fst H) gen-to-square) ∙ whitehead-invariant

