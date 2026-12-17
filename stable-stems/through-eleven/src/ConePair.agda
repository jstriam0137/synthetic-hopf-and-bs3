{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConePair where

-- Compare two maps out of a suspended cofiber by restricting to
-- the bottom cell and then detecting their difference at the top.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; ΩSuspAdjointIso; toSusp)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω→pres∙; Ω→const)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import Puppe using (Maps; module Loops; module Suspended)

S : Pointed₀ → Pointed₀
S X = Susp∙ (typ X)

module _ {X Y : Pointed₀} where
  down : Maps (S X) Y → Maps X (Ω Y)
  down = ST.map (Iso.inv ΩSuspAdjointIso)

  up : Maps X (Ω Y) → Maps (S X) Y
  up = ST.map (Iso.fun ΩSuspAdjointIso)

  abstract
    section : (x : Maps (S X) Y) → up (down x) ≡ x
    section = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (Iso.sec ΩSuspAdjointIso u)
    retract : (x : Maps X (Ω Y)) → down (up x) ≡ x
    retract = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (Iso.ret ΩSuspAdjointIso u)
    zero : up ∣ const∙ X (Ω Y) ∣₂ ≡ ∣ const∙ (S X) Y ∣₂
    zero = cong ∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl))
      where
      open import Cubical.Data.Sigma using (ΣPathP)
      open import Cubical.HITs.Susp using (north; south; merid)

module _ {A B Y : Pointed₀} (f : A →∙ B) where
  abstract
    pre : (x : Maps (S B) Y) →
      fst (Loops.pull Y f) (down x) ≡ down (ST.map (_∘∙ suspFun∙ (fst f)) x)
    pre = ST.elim (λ _ → ST.isSetPathImplicit) λ h →
      sym (retract ∣ Iso.inv ΩSuspAdjointIso h ∘∙ f ∣₂)
      ∙ cong down (Suspended.natural A Y f h)

    pull : (x : Maps B (Ω Y)) →
      up (fst (Loops.pull Y f) x) ≡ ST.map (_∘∙ suspFun∙ (fst f)) (up x)
    pull x = cong (up ∘ fst (Loops.pull Y f)) (sym (retract x))
      ∙ cong up (pre (up x)) ∙ section _

module _ {Y Z : Pointed₀} (d : Y →∙ Z) where
  post : (X : Pointed₀) → GroupHom (Loops.H Y X) (Loops.H Z X)
  post X = ST.map (Ω→ d ∘∙_) , makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt (λ x → Ω→pres∙ d (fst f x) (fst g x))))))

  abstract
    after : {X : Pointed₀} (x : Maps (S X) Y) →
      fst (post X) (down x) ≡ down (ST.map (d ∘∙_) x)
    after {X} = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ x → sym (Ω→∘ d u (toSusp X x)))))

    after-up : {X : Pointed₀} (x : Maps X (Ω Y)) →
      up (fst (post X) x) ≡ ST.map (d ∘∙_) (up x)
    after-up {X} x = cong (up ∘ fst (post X)) (sym (retract x))
      ∙ cong up (after (up x)) ∙ section _

    exchange : {X A : Pointed₀} (f : X →∙ A) (x : Maps A (Ω Y)) →
      fst (Loops.pull Z f) (fst (post A) x) ≡ fst (post X) (fst (Loops.pull Y f) x)
    exchange f = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-assoc (Ω→ d) u f)

module Compare {A B X Y Z : Pointed₀} (f : A →∙ B)
  (d : Y →∙ Z) (g : X →∙ PointedArrow.Cofiber f) where
  private
    open IsGroupHom
    module C = PointedArrow f
    module P = Loops.Sequence Y f
    module Q = Loops.Sequence Z f
    module H = GroupStr (snd (Loops.H Y C.Cofiber))
    module K = GroupStr (snd (Loops.H Y B))
    module L = GroupStr (snd (Loops.H Z C.Cofiber))
    module M = GroupStr (snd (Loops.H Y X))
    q = connecting∙ (fst f)

  module With (a b : S C.Cofiber →∙ Y)
    (low : ∣ a ∘∙ suspFun∙ (fst C.quotient) ∣₂ ≡ ∣ b ∘∙ suspFun∙ (fst C.quotient) ∣₂)
    (high : ∣ d ∘∙ a ∣₂ ≡ ∣ d ∘∙ b ∣₂) where
    private
      u = down ∣ a ∣₂
      v = down ∣ b ∣₂
      w = u H.· H.inv v

      abstract
        restrict : isInKer P.restrict w
        restrict = pres· (snd P.restrict) u (H.inv v)
          ∙ cong₂ K._·_ (pre C.quotient ∣ a ∣₂ ∙ cong down low ∙ sym (pre C.quotient ∣ b ∣₂))
            (presinv (snd P.restrict) v) ∙ K.·InvR _

        detect : isInKer (post d C.Cofiber) w
        detect = pres· (snd (post d C.Cofiber)) u (H.inv v)
          ∙ cong₂ L._·_ (after d ∣ a ∣₂ ∙ cong down high ∙ sym (after d ∣ b ∣₂))
            (presinv (snd (post d C.Cofiber)) v) ∙ L.·InvR _

    abstract
      conclude :
        ((x : Maps (S (S B)) Z) → ST.map (_∘∙ suspFun∙ (fst (suspFun∙ (fst f)))) x
          ≡ ∣ const∙ _ _ ∣₂) →
        ((x : Maps (S (S A)) Y) → ST.map (d ∘∙_) x ≡ ∣ const∙ _ _ ∣₂ →
          ST.map (_∘∙ suspFun∙ (fst (q ∘∙ g))) x ≡ ∣ const∙ _ _ ∣₂) →
        ∣ a ∘∙ suspFun∙ (fst g) ∣₂ ≡ ∣ b ∘∙ suspFun∙ (fst g) ∣₂
      conclude vanishes test = T.rec (ST.squash₂ _ _) (λ { (t , p) →
        apply t p (ker∈im (Q.at-top (fst (post d (S A)) t))
          (exchange d q t ∙ cong (fst (post d C.Cofiber)) p ∙ detect)) })
        (ker∈im (P.at-cone w) restrict)
        where
        open import Cubical.Algebra.Group.Morphisms using (isInIm)
        apply : (t : Maps (S A) (Ω Y)) → fst P.collapse t ≡ w →
          isInIm Q.suspended (fst (post d (S A)) t) →
          ∣ a ∘∙ suspFun∙ (fst g) ∣₂ ≡ ∣ b ∘∙ suspFun∙ (fst g) ∣₂
        apply t p = T.rec (ST.squash₂ _ _) λ { (j , e) →
          let
            hit = sym (after-up d t) ∙ cong up (sym e) ∙ pull (suspFun∙ (fst f)) j ∙ vanishes (up j)
            chain : fst (Loops.pull Y g) (fst P.collapse t) ≡ fst (Loops.pull Y (q ∘∙ g)) t
            chain = ST.elim {B = λ x → fst (Loops.pull Y g) (fst P.collapse x)
                ≡ fst (Loops.pull Y (q ∘∙ g)) x} (λ _ → ST.isSetPathImplicit)
                (λ z → cong ∣_∣₂ (∘∙-assoc z q g)) t
            diff = cong (up ∘ fst (Loops.pull Y g)) (sym p) ∙ cong up chain
              ∙ pull (q ∘∙ g) t ∙ test (up t) hit ∙ sym zero
            e₀ = sym (retract _) ∙ cong down diff ∙ retract _
            l = fst (Loops.pull Y g)
            r = snd (Loops.pull Y g)
            e₁ = sym (M.·IdR (l u)) ∙ cong (l u M.·_) (sym (M.·InvL (l v)))
              ∙ M.·Assoc (l u) (M.inv (l v)) (l v)
              ∙ cong (M._· l v) (cong (l u M.·_) (sym (presinv r v)) ∙ sym (pres· r u (H.inv v)) ∙ e₀)
              ∙ M.·IdL (l v)
          in sym (section _) ∙ cong up (sym (pre g ∣ a ∣₂) ∙ e₁ ∙ pre g ∣ b ∣₂) ∙ section _ }

-- A map on the suspended cone vanishing on the bottom comes from
-- the suspended connecting map.
module Restriction {A B Y : Pointed₀} (f : A →∙ B) where
  private
    module C = PointedArrow f
    module P = Loops.Sequence Y f
    q = connecting∙ (fst f)
  abstract
    factors : (h : S C.Cofiber →∙ Y) →
      ∣ h ∘∙ suspFun∙ (fst C.quotient) ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ Σ[ x ∈ Maps (S (S A)) Y ] ST.map (_∘∙ suspFun∙ (fst q)) x ≡ ∣ h ∣₂ ∥₁
    factors h p = T.map (λ { (t , e) → up t , sym (pull q t)
      ∙ cong up e ∙ section ∣ h ∣₂ })
      (ker∈im (P.at-cone (down ∣ h ∣₂))
        (pre C.quotient ∣ h ∣₂ ∙ cong down p ∙ sym (cong down zero) ∙ retract _))
