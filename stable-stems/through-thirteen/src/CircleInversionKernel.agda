{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInversionKernel where

-- A self-map preserving the twelve-cell acts trivially modulo the
-- ten-skeleton. The eleven-cell contributes only the fourth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; _≃_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; contract)
open import StemSeven.PairCollapse using (inc; module Under)
open import StableStems.Vanishing using (fourth-stem)
open import CellObstruction using (pointed)
open import FibreConeExcision using (module Attachment)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import SuspendedClasses
open IsGroupHom

S : Type₀ → Pointed₀
S A = Susp∙ (Susp^' 12 A)

module _ {X : Type₀} (a : S₊ 11 → X) (dim : Dim.Dimension ℓ-zero 11 X)
  (h : P.cofib a → P.cofib a) (fixed : collapse ∘ h ≡ collapse) where
  private
    module Factor {Y : Type₀} (f : P.cofib a → Y) (p : (x : X) → f (P.inr x) ≡ f (P.inl tt)) where
      r : S₊ 12 → Y
      r north = f (P.inl tt)
      r south = f (P.inl tt)
      r (merid z i) = (cong f (P.push z) ∙ p (a z)) i
      agree : (x : P.cofib a) → f x ≡ r (collapse x)
      agree (P.inl tt) = refl
      agree (P.inr x) = p x
      agree (P.push z i) j = compPath-filler (cong f (P.push z)) (p (a z)) j i
  abstract
    invariant : (k : ℕ) {Y : Type₀} → isConnected (k + 13) Y →
      (f : Susp^' k (P.cofib a) → Y) → T.∥ f ∘ up k h ≡ f ∥₁
    invariant 0 c f = T.map (λ p → funExt λ x → Factor.agree f p (h x)
      ∙ cong (Factor.r f p) (funExt⁻ fixed x) ∙ sym (Factor.agree f p x))
      (dim (λ x → f (P.inr x) ≡ f (P.inl tt)) (λ _ → isConnectedPath 12 c _ _))
    invariant (suc k) c f = T.map (λ p → funExt λ
      { north → refl ; south → refl ; (merid x i) j → p j x i })
      (invariant k (isConnectedPath (k + 13) c _ _) (λ x → cong f (merid x)))

module TwoCells {A : Type₀} (c : isConnected 4 A)
  (a : S₊ 10 → A) (b : S₊ 11 → P.cofib a)
  (dim : Dim.Dimension ℓ-zero 11 (P.cofib a)) where
  X = S (P.cofib a)
  Y = S (P.cofib b)
  i : S A →∙ X
  i = up 13 (inc a) , refl
  j : X →∙ Y
  j = up 13 (inc b) , refl
  private
    abstract
      ca : isConnectedFun 11 (inc a)
      ca = inrConnected 11 (λ _ → tt) a (isConnected→isConnectedFun 11 (sphereConnected 10))
      cb : isConnectedFun 25 (fst j)
      cb = cf-up 13 12 (inc b)
        (inrConnected 12 (λ _ → tt) b (isConnected→isConnectedFun 12 (sphereConnected 11)))
      cx : isConnected 4 (P.cofib a)
      cx = isConnectedFun→isConnected 4 (isConnectedFunCancel (inc a) (λ _ → tt) 3
        (isConnectedFunSubtr 3 8 _ ca) (isConnected→isConnectedFun 4 c))

    module B = Attachment 27 16 13 refl (c-up 13 4 c) i
      (isConnectedFunSubtr 14 10 _ (cf-up 13 11 (inc a) ca))
    module D = Attachment 27 16 13 refl (c-up 13 4 cx) j (isConnectedFunSubtr 14 11 _ cb)
    module V = GroupStr (snd (π'Gr 27 Y))
    module U = GroupStr (snd (π'Gr 27 D.Y))
    abstract
      via : (x : π' 28 X) → isInIm (π'∘∙Hom 27 i) x
      via x = B.kernel x (zero x)
        where
        e : typ B.Y ≃ S₊ 24
        e = quotient 13 (inc a) (Under.sphere a)
        zero : (x : π' 28 X) → isInKer (π'∘∙Hom 27 B.j) x
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u → pointed (B.j ∘∙ u)
          (T.map (λ p → invEq e (fst e (pt B.Y)) , funExt λ z → sym (retEq e _)
            ∙ cong (invEq e) (funExt⁻ p z))
            (contract 27 {A = Cubical.HITs.Sn.S₊∙ 24} (isConnectedSubtr 2 23 (sphereConnected 24))
              (λ v → isContr→isProp (fourth-stem 18) v _) (fst e ∘ fst (B.j ∘∙ u)) (fst e (pt B.Y))))

  H : (P.cofib b → P.cofib b) → Y →∙ Y
  H h = up 13 h , refl
  abstract
    difference : (h : P.cofib b → P.cofib b) → collapse ∘ h ≡ collapse →
      (x : π' 28 Y) → isInIm (π'∘∙Hom 27 j) (x V.· V.inv (fst (π'∘∙Hom 27 (H h)) x))
    difference h f x = D.kernel _ (pres· (snd d) _ _
      ∙ cong₂ U._·_ (sym (eq x)) (presinv (snd d) _) ∙ U.·InvR _)
      where
      d : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 27 Y) (π'Gr 27 D.Y)
      d = π'∘∙Hom 27 D.j
      c' : isConnected 26 (typ D.Y)
      c' = isConnectedCofib 24 {f = fst j} cb
      eq : (x : π' 28 Y) → fst d (fst (π'∘∙Hom 27 (H h)) x) ≡ fst d x
      eq = ST.elim (λ _ → ST.isSetPathImplicit) λ u → T.rec (ST.squash₂ _ _)
        (λ p → SuspendedClasses.pointed (isConnectedSubtr 3 23 c')
          (D.j ∘∙ (H h ∘∙ u)) (D.j ∘∙ u) (cong (_∘ fst u) p))
        (invariant b dim h f 13 c' (fst D.j))

  earlier : (x : π' 28 X) → isInIm (π'∘∙Hom 27 i) x
  earlier = via
