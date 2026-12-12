{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunSquare where

-- The fifth and fourth James rims in Whitehead coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection; isConnectedFun≤)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.Morphisms
open import HopfLiftDesuspension using (suspend-composite-at)
open import HopfKernel.Brunerie using (module Critical)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import SuspendedEtaChain using (η₃)
open import StemSeven.SquareTests using (η²; η₈; η₉; Four; Five)
open import StemSeven.LowerRims using (module A; module B; module C)
open import StemSeven.JamesEta using (η₆; η₇; wη; module W₄; module W₅)
import StemSeven.JamesStage as J
import StemSeven.OddKernel as K
import StemSeven.EtaPre as E

η : (k : ℕ) → S₊∙ (4 + k) →∙ S₊∙ (3 + k)
η 0 = η₃
η (suc k) = suspMap (3 + k) (η k)

eta2 : (k : ℕ) → S₊∙ (5 + k) →∙ S₊∙ (3 + k)
eta2 k = η k ∘∙ η (suc k)

module At (k : ℕ) where
  module M = J.At k
  module W = Critical k
  forget : M.Q.fib →∙ M.X
  forget = fst , refl
  attaching = [_∣_]-pre {n = (suc k)} {m = (suc k)} (idfun∙ M.X) (idfun∙ M.X)
  fold-to-pre : (x : join (S₊ (suc k)) (S₊ (suc k)))
    → fold⋁ (M.J₂.W x) ≡ fst attaching x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  abstract
    compare : forget ∘∙ M.rim ≡ W.w
    compare = ΣPathP (funExt (λ a → fold-to-pre (sphere→Join (suc k) (suc k) a)) , refl)


module Pre = E.With η₈
by = Pre.At.by (S₊∙ 5)
module Trace = K.Step 2 7

abstract
  four-square : fst B.column ST.∣ η² ∣₂ ≡ ST.∣ W₄.w ∘∙ η² ∣₂
  four-square = cong ST.∣_∣₂ (sym (∘∙-assoc (At.forget 2) (J.At.rim 2) η²)
    ∙ cong (_∘∙ η²) (At.compare 2))

  five-square : fst C.column ST.∣ η₉ ∣₂ ≡ fst by W₅.square
  five-square = cong ST.∣_∣₂ (sym (∘∙-assoc (At.forget 3) (J.At.rim 3) η₉)
    ∙ cong (_∘∙ η₉) (At.compare 3))

private
  abstract
    raise : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
      → ((x : π' (5 + k) (S₊∙ (3 + k))) → PT.∥ (x ≡ 1π' _) ⊎ (x ≡ ST.∣ eta2 k ∣₂) ∥₁)
      → (x : π' (6 + k) (S₊∙ (4 + k))) → PT.∥ (x ≡ 1π' _) ⊎ (x ≡ ST.∣ eta2 (suc k) ∣₂) ∥₁
    raise k c choose = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
      PT.rec PT.squash₁ (λ { (g , p) → PT.map
        (λ { (inl r) → inl (cong ST.∣_∣₂ (sym p) ∙ cong (fst E) r ∙ IsGroupHom.pres1 (snd E))
           ; (inr r) → inr (cong ST.∣_∣₂ (sym p) ∙ cong (fst E) r ∙ cong ST.∣_∣₂
             (suspend-composite-at (3 + k) (4 + k) (η k) (η (suc k)))) })
        (choose ST.∣ g ∣₂) }) (isConnectedSuc→isSurjection {n = 0} (isConnectedFun≤ 1 _ _ c (isConnectedSuspMap (4 + k) (2 + k))) f)
      where
      E : GroupHom (π'Gr (4 + k) (S₊∙ (3 + k))) (π'Gr (5 + k) (S₊∙ (4 + k)))
      E = suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + k)


abstract
  choose : (x : π' 9 (S₊∙ 7)) → PT.∥ (x ≡ 1π' _) ⊎ (x ≡ ST.∣ η² ∣₂) ∥₁
  choose = raise 3 (3 , refl) (raise 2 (2 , refl) (raise 1 (1 , refl)
    (raise 0 (0 , refl) five-three-choice)))

  cases : (x : π' 9 (S₊∙ 4)) → isInKer A.E x →
    PT.∥ (x ≡ 1π' 9) ⊎ (x ≡ ST.∣ W₄.w ∘∙ η² ∣₂) ∥₁
  cases x p = PT.rec PT.squash₁ (λ { (y , r) → PT.map
    (λ { (inl u) → inl (sym r ∙ cong (fst B.column) u ∙ IsGroupHom.pres1 (snd B.column))
       ; (inr u) → inr (sym r ∙ cong (fst B.column) u ∙ four-square) })
    (choose y) }) (Trace.trace (1 , refl) (0 , refl) x p)
