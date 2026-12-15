{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeDifference where

-- Compare extensions along a suspended bottom inclusion. Their difference
-- factors through the top cell. The projection of this factor can still
-- vary by a composite with the suspended attaching map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; suspFun; suspFun∙; merid; ΩSuspAdjointIso; toSusp)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω→const; Ω→pres∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import Puppe using (Maps; module Loops; module Spheres)

Σ⁺ : Pointed₀ → Pointed₀
Σ⁺ X = Susp∙ (typ X)

open import SuspendedClasses public using (up∙) renaming (S to suspend)

private
  open IsGroupHom

  pre : {A B Y : Pointed₀} → A →∙ B → Maps B Y → Maps A Y
  pre g = ST.map (_∘∙ g)

  module Adj (X Y : Pointed₀) where
    e : Iso (Maps (Σ⁺ X) Y) (Maps X (Ω Y))
    e = ST.setTruncIso (invIso ΩSuspAdjointIso)
    down = Iso.fun e
    up = Iso.inv e

    abstract
      natural : {A : Pointed₀} (f : X →∙ A) (v : Maps (Σ⁺ A) Y) →
        down (pre (suspFun∙ (fst f)) v) ≡ pre f (ST.map (Iso.inv ΩSuspAdjointIso) v)
      natural {A} f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ a →
          cong (λ z → sym z ∙∙ cong (fst (g ∘∙ suspFun∙ (fst f))) (toSusp X a) ∙∙ z)
            (sym (lUnit (snd g)))
          ∙ cong (λ z → sym (snd g) ∙∙ cong (fst g) z ∙∙ snd g)
            (cong-∙ (suspFun (fst f)) (merid a) (sym (merid (pt X))))
          ∙ cong (λ z → sym (snd g) ∙∙ cong (fst g) (merid (fst f a) ∙ sym (merid z)) ∙∙ snd g)
            (snd f)))

      point : down ∣ const∙ (Σ⁺ X) Y ∣₂ ≡ ∣ const∙ X (Ω Y) ∣₂
      point = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ a → cong (λ h → fst h (toSusp X a)) Ω→const))

      post : {Z : Pointed₀} (u : Y →∙ Z) (g : Σ⁺ X →∙ Y) →
        ST.map (Iso.inv (ΩSuspAdjointIso {A = X})) ∣ u ∘∙ g ∣₂
          ≡ ST.map (Ω→ u ∘∙_) (down ∣ g ∣₂)
      post u g = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ a → Ω→∘ u g (toSusp X a)))

  -- Suspension preserves exactness after testing into every loop space.
  Exact : {A B C : Pointed₀} → A →∙ B → B →∙ C → Type₁
  Exact {A} {B} {C} i q = (Y : Pointed₀) (x : Maps B (Ω Y)) →
    pre i x ≡ ∣ const∙ A (Ω Y) ∣₂ →
      PT.∥ Σ[ w ∈ Maps C (Ω Y) ] pre q w ≡ x ∥₁

  module ExactSusp {A B C : Pointed₀} (i : A →∙ B) (q : B →∙ C) where
    abstract
      step : Exact i q → Exact (suspFun∙ (fst i)) (suspFun∙ (fst q))
      step exact Y x p = PT.map (λ { (w , eq) → Z.up w ,
        sym (Iso.ret M.e _) ∙ cong M.up
          (M.natural q _ ∙ cong (pre q) (Iso.sec Z.e w) ∙ eq)
        ∙ Iso.ret M.e x }) (exact (Ω Y) (M.down x) killed)
        where
        module D = Adj A (Ω Y)
        module M = Adj B (Ω Y)
        module Z = Adj C (Ω Y)
        killed : pre i (M.down x) ≡ ∣ const∙ A (Ω (Ω Y)) ∣₂
        killed = sym (D.natural i x) ∙ cong D.down p ∙ D.point

  module Raise {A B C : Pointed₀} (i : A →∙ B) (q : B →∙ C) where
    iterate : (n : ℕ) → Exact i q → Exact (up∙ n i) (up∙ n q)
    iterate zero e = e
    iterate (suc n) e = ExactSusp.step (up∙ n i) (up∙ n q) (iterate n e)

  module Coeff (Y : Pointed₀) where
    open Loops Y using (H)

    post : {Z : Pointed₀} (u : Y →∙ Z) (X : Pointed₀) → GroupHom (H X) (Loops.H Z X)
    post u X .fst = ST.map (Ω→ u ∘∙_)
    post u X .snd = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ g h →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ a → Ω→pres∙ u (fst g a) (fst h a))))

    abstract
      square : {Z A B : Pointed₀} (u : Y →∙ Z) (q : A →∙ B) (w : Maps B (Ω Y)) →
        pre q (fst (post u B) w) ≡ fst (post u A) (pre q w)
      square u q = ST.elim (λ _ → ST.isSetPathImplicit) λ w → cong ∣_∣₂ (∘∙-assoc (Ω→ u) w q)

  -- Work additively in the first adjoint, where all pullbacks are
  -- group homomorphisms. Keep representatives only under truncation.
  module Factor {A B C : Pointed₀} (i : A →∙ B) (q : B →∙ C)
    (exact : Exact i q) (Y : Pointed₀) where
    module D = Adj B Y
    module H = GroupStr (snd (Loops.H Y B))
    module I = GroupStr (snd (Loops.H Y A))
    module U = Adj C Y
    private
      pull = Loops.pull Y i

    abstract
      split : (a b : Maps B (Ω Y)) → pre i a ≡ pre i b →
        PT.∥ Σ[ w ∈ (Σ⁺ C →∙ Y) ] a ≡ b H.· pre q (U.down ∣ w ∣₂) ∥₁
      split a b agree = PT.rec PT.squash₁ (λ { (v , p) → represent (U.up v)
        (sym (H.·IdL a) ∙ cong (H._· a) (sym (H.·InvR b))
         ∙ sym (H.·Assoc b (H.inv b) a)
         ∙ cong (b H.·_) (sym p ∙ cong (pre q) (sym (Iso.sec U.e v)))) })
        (exact Y (H.inv b H.· a) kernel)
        where
        kernel : pre i (H.inv b H.· a) ≡ I.1g
        kernel = pres· (snd pull) (H.inv b) a
          ∙ cong₂ I._·_ (presinv (snd pull) b) agree ∙ I.·InvL (pre i b)
        represent : (v : Maps (Σ⁺ C) Y) → a ≡ b H.· pre q (U.down v) →
          PT.∥ Σ[ w ∈ (Σ⁺ C →∙ Y) ] a ≡ b H.· pre q (U.down ∣ w ∣₂) ∥₁
        represent = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) λ w p → PT.∣ w , p ∣₁

  module Sphere (n : ℕ) (T : Pointed₀) where
    private
      Y = Σ⁺ T
      S = S₊∙ (suc n)
      e = Spheres.sphere T n
      module J = GroupStr (snd (π'Gr (suc n) Y))
      module K = GroupStr (snd (Loops.H Y S))
      module D = Adj S Y

    abstract
      detects : (a b c : Maps (Σ⁺ S) Y) → D.down a ≡ D.down b K.· D.down c →
        a ≡ b J.· c
      detects a b c p = sym (retEq (fst e) a) ∙ cong (invEq (fst e))
        (p ∙ sym (pres· (snd e) b c)) ∙ retEq (fst e) (b J.· c)

  module Compare {D B E : Pointed₀} (m n : ℕ) {T U : Pointed₀}
    (i : D →∙ B) (q : B →∙ S₊∙ (suc n)) (η : S₊∙ (suc n) →∙ E)
    (at-bottom : Exact i q) (at-top : Exact q η)
    (v : S₊∙ (suc m) →∙ B) (A L : Σ⁺ B →∙ Σ⁺ T) (u : Σ⁺ T →∙ Σ⁺ U)
    (f : S₊∙ (suc (suc n)) →∙ Σ⁺ U)
    (agree : ∣ A ∘∙ suspFun∙ (fst i) ∣₂ ≡ ∣ L ∘∙ suspFun∙ (fst i) ∣₂)
    (kill : ∣ u ∘∙ L ∣₂ ≡ ∣ const∙ _ _ ∣₂)
    (top : ∣ u ∘∙ A ∣₂ ≡ ∣ f ∘∙ suspFun∙ (fst q) ∣₂) where
    private
      Y = Σ⁺ T
      Z = Σ⁺ U
      S = S₊∙ (suc m)
      C = S₊∙ (suc n)
      raise : {F G : Pointed₀} → F →∙ G → Σ⁺ F →∙ Σ⁺ G
      raise h = suspFun∙ (fst h)
      module H = GroupStr (snd (Loops.H Y B))
      module J = GroupStr (snd (Loops.H Z B))
      module K = GroupStr (snd (Loops.H Z C))
      module R = GroupStr (snd (π'Gr (suc n) Z))
      module P = GroupStr (snd (π'Gr (suc m) Y))
      module I = Adj D Y
      module M = Adj B Y
      module N = Adj C Y
      module Q = Adj B Z
      module F = Adj C Z
      module W = Adj E Z
      module V = Adj S Y
      module G = Coeff Y
      a = M.down ∣ A ∣₂
      b = M.down ∣ L ∣₂
      c = F.down ∣ f ∣₂

      abstract
        same : pre i a ≡ pre i b
        same = sym (I.natural i ∣ A ∣₂) ∙ cong I.down agree ∙ I.natural i ∣ L ∣₂

        zero-image : fst (G.post u B) b ≡ J.1g
        zero-image = sym (M.post u L) ∙ cong Q.down kill ∙ Q.point

        top-image : fst (G.post u B) a ≡ pre q c
        top-image = sym (M.post u A) ∙ cong Q.down top ∙ Q.natural q ∣ f ∣₂

      module Term (w : Σ⁺ C →∙ Y) (p : a ≡ b H.· pre q (N.down ∣ w ∣₂)) where
        private
          r = N.down ∣ w ∣₂
          d = F.down ∣ u ∘∙ w ∣₂

        abstract
          evaluation : ∣ A ∘∙ raise v ∣₂ ≡ ∣ L ∘∙ raise v ∣₂ P.· ∣ w ∘∙ (raise q ∘∙ raise v) ∣₂
          evaluation = Sphere.detects m T ∣ A ∘∙ raise v ∣₂ ∣ L ∘∙ raise v ∣₂ ∣ w ∘∙ (raise q ∘∙ raise v) ∣₂
            (V.natural v ∣ A ∣₂ ∙ cong (pre v) p
            ∙ pres· (snd (Loops.pull Y v)) b (pre q r)
            ∙ cong₂ (GroupStr._·_ (snd (Loops.H Y S)))
              (sym (V.natural v ∣ L ∣₂))
              (cong (pre v) (sym (M.natural q ∣ w ∣₂))
                ∙ sym (V.natural v ∣ w ∘∙ raise q ∣₂)
                ∙ cong V.down (cong ∣_∣₂ (∘∙-assoc w (raise q) (raise v)))))

          comparison : pre q d ≡ pre q c
          comparison = cong (pre q) (N.post u w) ∙ G.square u q r
            ∙ sym (J.·IdL _) ∙ cong (J._· fst (G.post u B) (pre q r)) (sym zero-image)
            ∙ sym (pres· (snd (G.post u B)) b (pre q r))
            ∙ cong (fst (G.post u B)) (sym p) ∙ top-image

          projected : (h : Σ⁺ E →∙ Z) → d ≡ c K.· pre η (W.down ∣ h ∣₂) →
            ∣ u ∘∙ w ∣₂ ≡ ∣ f ∣₂ R.· ∣ h ∘∙ raise η ∣₂
          projected h eq = Sphere.detects n U ∣ u ∘∙ w ∣₂ ∣ f ∣₂ ∣ h ∘∙ raise η ∣₂
            (eq ∙ cong (c K.·_) (sym (F.natural η ∣ h ∣₂)))

          ambiguity : PT.∥ Σ[ h ∈ (Σ⁺ E →∙ Z) ] ∣ u ∘∙ w ∣₂ ≡ ∣ f ∣₂ R.· ∣ h ∘∙ raise η ∣₂ ∥₁
          ambiguity = PT.map (λ { (h , e) → h , projected h e })
            (Factor.split q η at-top Z d c comparison)

    abstract
      factor : PT.∥ Σ[ w ∈ (Σ⁺ C →∙ Y) ] Σ[ h ∈ (Σ⁺ E →∙ Z) ]
        (∣ A ∘∙ raise v ∣₂ ≡ ∣ L ∘∙ raise v ∣₂ P.· ∣ w ∘∙ (raise q ∘∙ raise v) ∣₂)
        × (∣ u ∘∙ w ∣₂ ≡ ∣ f ∣₂ R.· ∣ h ∘∙ raise η ∣₂) ∥₁
      factor = PT.rec PT.squash₁ (λ { (w , p) →
        PT.map (λ { (h , eq) → w , h , Term.evaluation w p , eq }) (Term.ambiguity w p) })
        (Factor.split i q at-bottom Y a b same)

module On (η : S₊∙ 7 →∙ S₊∙ 6) {T : Pointed₀} where
  private
    module C = PointedArrow η
    B = C.Cofiber
    Z = Σ⁺ T
    i = C.quotient
    q = connecting∙ (fst η)
    module P = GroupStr (snd (π'Gr 22 Z))
    module R = GroupStr (snd (π'Gr 19 (S₊∙ 17)))

    abstract
      at-bottom : Exact (up∙ 11 i) (up∙ 11 q)
      at-bottom = Raise.iterate i q 11 λ Y x → ker∈im (Loops.Sequence.at-cone Y η x)

      at-top : Exact (up∙ 11 q) (up∙ 12 η)
      at-top = Raise.iterate q (up∙ 1 η) 11 λ Y x → ker∈im (Loops.Sequence.at-top Y η x)

  abstract
    factor : (v : S₊∙ 11 →∙ B) (A L : suspend 12 B →∙ Z)
      (u : Z →∙ S₊∙ 17) (f : S₊∙ 20 →∙ S₊∙ 17) →
      ∣ A ∘∙ up∙ 12 i ∣₂ ≡ ∣ L ∘∙ up∙ 12 i ∣₂ →
      ∣ u ∘∙ L ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      ∣ u ∘∙ A ∣₂ ≡ ∣ f ∘∙ up∙ 12 q ∣₂ →
      PT.∥ Σ[ w ∈ (S₊∙ 20 →∙ Z) ] Σ[ h ∈ (S₊∙ 19 →∙ S₊∙ 17) ]
        (∣ A ∘∙ up∙ 12 v ∣₂ ≡ ∣ L ∘∙ up∙ 12 v ∣₂ P.· ∣ w ∘∙ (up∙ 12 q ∘∙ up∙ 12 v) ∣₂)
        × (∣ u ∘∙ w ∣₂ ≡ ∣ f ∣₂ R.· ∣ h ∘∙ up∙ 13 η ∣₂) ∥₁
    factor v A L u f agree kill top = Compare.factor 21 18 {T = T} {U = S₊∙ 16}
      (up∙ 11 i) (up∙ 11 q) (up∙ 12 η) at-bottom at-top (up∙ 11 v) A L u f agree kill top
