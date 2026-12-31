{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CoprimeLoops where

-- An invertible coefficient acts invertibly on iterated mapping spaces.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; EM≃ΩEM+1; EM→ΩEM+1-hom; →∙EMPath)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Iso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
import WordDiagonal
import WordTransfer
import LoopMultiple

module At (A : AbGroup ℓ-zero) where
  module M = WordDiagonal.On.M 2 (WordTransfer.On.letters 0) A
  G = AbGroup→Group A
  module G = GroupStr (snd G)
  open M using (scale)

  private
    at-zero : (k : ℕ) (x : fst G) → scale k 0 x ≡ pos (suc k) ℤ[ G ]· x
    at-zero zero x = sym (G.·IdR x)
    at-zero (suc k) x = cong (x G.·_) (at-zero k x)

    base : (p k : ℕ) → Killed p G → Inverse p (suc k) → isEquiv (scale k 0)
    base p k h (i , t) = isoToIsEquiv (iso (scale k 0) (pos i ℤ[ G ]·_)
      (λ x → at-zero k _ ∙ sym (multiply G x (suc k) i)
        ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm (suc k) i) ∙ multiply G x i (suc k) ∙ t G x (h x))
      (λ x → cong (pos i ℤ[ G ]·_) (at-zero k x) ∙ t G x (h x)))

  module Loops (n : ℕ) where
    Z = EM∙ A (suc n)
    module L = LoopMultiple.On Z
    open L using (pow)
    e = EM≃ΩEM+1 {G = A} n
    private
      action : (k : ℕ) (x : EM A n) → fst (pow (suc k)) (fst e x) ≡ fst e (scale k n x)
      action zero x = sym (rUnit _)
      action (suc k) x = cong (fst e x ∙_) (action k x) ∙ sym (EM→ΩEM+1-hom n x _)
    abstract
      invert : (p k : ℕ) → Killed p G → Inverse p (suc k) → isEquiv (fst (pow (suc k)))
      invert p k h u = rCancelIsEquiv (fst (pow (suc k))) (fst e)
        (subst isEquiv (sym (funExt (action k)))
          (snd (compEquiv (scale k n , M.By.lift k n (base p k h u)) e))) (snd e)

module Maps (X Z : Pointed₀) where
  Y = (X →∙ Z ∙)
  module P = LoopMultiple.On Y
  module Q = LoopMultiple.On Z
  u = ΩfunExtIso X Z
  private
    eval : typ X → typ Y → typ Z
    eval x f = fst f x

    action : (k : ℕ) (p : typ (Ω Y)) (x : typ X) →
      cong (eval x) (fst (P.pow k) p) ≡ fst (Q.pow k) (cong (eval x) p)
    action zero p x = refl
    action (suc k) p x = cong-∙ (eval x) p (fst (P.pow k) p)
      ∙ cong (cong (eval x) p ∙_) (action k p x)

  abstract
    lift : (k : ℕ) → isEquiv (fst (Q.pow k)) → isEquiv (fst (P.pow k))
    lift k e = lCancelIsEquiv (Iso.fun u) (fst (P.pow k))
      (subst isEquiv (sym (funExt comm)) (snd (compEquiv (_ , isoToIsEquiv u) (_ , isoToIsEquiv post))))
      (isoToIsEquiv u)
      where
      post : Iso (X →∙ Ω Z) (X →∙ Ω Z)
      post = pre∘∙equiv ((fst (Q.pow k) , e) , snd (Q.pow k))
      comm : (p : typ (Ω Y)) → Iso.fun u (fst (P.pow k) p) ≡ Iso.fun post (Iso.fun u p)
      comm p = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (action k p))

Cancel : ℕ → ℕ → Pointed₀ → Type
Cancel k d Z = (x : fst H) → pos k ℤ[ H ]· x ≡ z → x ≡ z
  where H = π'Gr d Z
        z = GroupStr.1g (snd H)

abstract
  cancel : (k d : ℕ) (W : Pointed₀) → isEquiv (fst (LoopMultiple.On.pow W k)) → Cancel k d (Ω W)
  cancel k d W e x p = sym (retEq f x)
    ∙ cong (invEq f) (L.By.action k d x ∙ p ∙ sym (IsGroupHom.pres1 (snd a)))
    ∙ retEq f _
    where
    module L = LoopMultiple.On W
    a : GroupEquiv (π'Gr d (Ω W)) (π'Gr d (Ω W))
    a = π'Iso {A = Ω W} {B = Ω W} d ((fst (L.pow k) , e) , snd (L.pow k))
    f : fst (π'Gr d (Ω W)) ≃ fst (π'Gr d (Ω W))
    f = fst a

  cohomology : (X : Pointed₀) (A : AbGroup ℓ-zero) (p k n d : ℕ)
    → Killed p (AbGroup→Group A) → Inverse p (suc k)
    → Cancel (suc k) d (X →∙ EM∙ A n ∙)
  cohomology X A p k n d h i = subst (Cancel (suc k) d) (→∙EMPath X n)
    (cancel (suc k) d (X →∙ EM∙ A (suc n) ∙) (Maps.lift X (EM∙ A (suc n)) (suc k)
      (At.Loops.invert A n p k h i)))
