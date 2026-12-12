{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BundleStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Pushout
open import StemSeven.CellCollapse using (collapse)

private
  module FibreCone where
    -- Distribute a suspended fibre over an attachment. Attach the
    -- cell at one pole, and then the join of the equator and the rim.
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit; leftright)
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
    open import Cubical.Data.Sigma using (_×_; ≡-×)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Susp using (Susp; north; south; merid)

    SuspP : Type₀ → Type₀
    SuspP D = Pushout {A = D} (λ _ → tt) (λ _ → tt)

    module Attach {A B D : Type₀} (r : A × SuspP D → B) where
      u : A → B
      u a = r (a , inl tt)

      private
        south-r : A → B
        south-r a = r (a , inr tt)

        link : (x : A × D) → u (fst x) ≡ south-r (fst x)
        link (a , d) i = r (a , push d i)

        open 3x3-span
        diag : 3x3-span
        A00 diag = Unit
        A02 diag = D
        A04 diag = Unit
        A20 diag = A
        A22 diag = A × D
        A24 diag = A
        A40 diag = B
        A42 diag = A
        A44 diag = A
        f10 diag _ = tt
        f12 diag = snd
        f14 diag _ = tt
        f30 diag = u
        f32 diag = fst
        f34 diag = idfun A
        f01 diag _ = tt
        f03 diag _ = tt
        f21 diag = fst
        f23 diag = fst
        f41 diag = south-r
        f43 diag = idfun A
        H11 diag _ = refl
        H13 diag _ = refl
        H31 diag x = sym (link x)
        H33 diag _ = refl

        product : Iso (A2□ diag) (A × SuspP D)
        Iso.fun product (inl a) = a , inl tt
        Iso.fun product (inr a) = a , inr tt
        Iso.fun product (push (a , d) i) = a , push d i
        Iso.inv product (a , inl tt) = inl a
        Iso.inv product (a , inr tt) = inr a
        Iso.inv product (a , push d i) = push (a , d) i
        Iso.sec product (a , inl tt) = refl
        Iso.sec product (a , inr tt) = refl
        Iso.sec product (a , push d i) = refl
        Iso.ret product (inl a) = refl
        Iso.ret product (inr a) = refl
        Iso.ret product (push (a , d) i) = refl

        base : A4□ diag ≃ B
        base = invEquiv (pushoutIdfunEquiv south-r)

        left : (x : A2□ diag) → f1□ diag x ≡ snd (Iso.fun product x)
        left (inl a) = refl
        left (inr a) = refl
        left (push (a , d) i) j = doubleCompPath-filler refl (push d) refl (~ j) i

        right : (x : A2□ diag) → fst base (f3□ diag x) ≡ r (Iso.fun product x)
        right (inl a) = refl
        right (inr a) = refl
        right (push x i) j = (cong-∙∙ (fst base) (λ k → inl (link x k)) (push (fst x)) refl
          ∙ sym (leftright (link x) refl) ∙ sym (rUnit (link x))) j i

        rows : A○□ diag ≃ Pushout snd r
        rows = pushoutEquiv (f1□ diag) (f3□ diag) snd r
          (isoToEquiv product) (idEquiv _) base (funExt left) (funExt right)

        tip : Unit ≃ A□4 diag
        tip = pushoutIdfunEquiv (λ _ → tt)

        contract : isProp (A□4 diag)
        contract x y = sym (secEq tip x) ∙ secEq tip y

      Rim = Pushout {A = A × D} snd fst
      v : Rim → cofib u
      v = f□1 diag

      private
        columns : cofib v ≃ A□○ diag
        columns = compEquiv (symPushout _ _) (pushoutEquiv v (λ _ → tt)
          (f□1 diag) (f□3 diag) (idEquiv _) (idEquiv _) tip refl
          (funExt λ _ → contract _ _))

      equiv : cofib v ≃ Pushout snd r
      equiv = compEquiv columns (compEquiv (isoToEquiv (3x3-Iso diag)) rows)

      on-base : (b : B) → fst equiv (inr (inr b)) ≡ inr b
      on-base _ = refl

      private
        along : (a : A) (d : D) → merid a ≡ cong (collapse {u = u}) (λ i → v (push (a , d) i))
        along a d = rUnit (merid a)
          ∙ sym (cong-∙∙ (collapse {u = u}) refl (push a) (λ i → inr (link (a , d) i)))

      null : (x : Rim) → north ≡ collapse (v x)
      null (inl d) = refl
      null (inr a) = merid a
      null (push (a , d) i) j = (doubleWhiskFiller {A = λ k → north ≡ collapse (v (push (a , d) k))}
        refl (λ s t → collapse (v (push (a , d) (s ∧ t)))) (sym (along a d)) i1) i j

private
  module BundleCell where
    -- A circle bundle over one cell adds two cells to the total space.
    -- The collapse to the first new sphere extends over the second cell.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Bool using (Bool)
    open import Cubical.Data.Sigma using (_×_; ΣUnit; ≃-×)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Susp using (Susp; north; south; merid; Susp-iso-joinBool)
    open import Cubical.HITs.Sn using (S₊; IsoSucSphereSusp)
    open import Cubical.HITs.S1 using (S¹)
    open import Cubical.HITs.Join using (joinPushout≃join)
    open FibreCone using (SuspP; module Attach)

    private
      circle : Iso (SuspP Bool) (Susp Bool)
      Iso.fun circle (inl tt) = north
      Iso.fun circle (inr tt) = south
      Iso.fun circle (push b i) = merid b i
      Iso.inv circle north = inl tt
      Iso.inv circle south = inr tt
      Iso.inv circle (merid b i) = push b i
      Iso.sec circle north = refl
      Iso.sec circle south = refl
      Iso.sec circle (merid b i) = refl
      Iso.ret circle (inl tt) = refl
      Iso.ret circle (inr tt) = refl
      Iso.ret circle (push b i) = refl

      module At {A X : Type₀} (w : A → X) (F : cofib w → Type₀) (ch : F (inl tt) ≃ S¹) where
        B = Σ X (F ∘ inr)
        phi : SuspP Bool ≃ F (inl tt)
        phi = compEquiv (isoToEquiv circle)
          (invEquiv (compEquiv ch (isoToEquiv (IsoSucSphereSusp 0))))

        r : A × SuspP Bool → B
        r = PushoutΣR (λ _ → tt) w F ∘ fst (≃-× (idEquiv A) phi)

        module C = Attach r
        rim : Susp A ≃ C.Rim
        rim = compEquiv (isoToEquiv Susp-iso-joinBool)
          (compEquiv (invEquiv (joinPushout≃join A Bool)) (symPushout fst snd))

        v : Susp A → cofib C.u
        v = C.v ∘ fst rim

        to-cell : cofib v ≃ cofib C.v
        to-cell = pushoutEquiv (λ _ → tt) v (λ _ → tt) C.v rim (idEquiv _) (idEquiv _) refl refl

        to-flat : Pushout snd r ≃ PushoutΣ (λ _ → tt) w F
        to-flat = pushoutEquiv snd r (PushoutΣL (λ _ → tt) w F) (PushoutΣR (λ _ → tt) w F)
          (≃-× (idEquiv A) phi) (compEquiv phi (invEquiv (ΣUnit (F ∘ inl)))) (idEquiv _) refl refl

        equivalent : cofib v ≃ Σ (cofib w) F
        equivalent = compEquiv to-cell (compEquiv C.equiv
          (compEquiv to-flat (invEquiv (ΣPushout≃PushoutΣ (λ _ → tt) w F))))

        base : (x : B) → fst equivalent (inr (inr x)) ≡ (inr (fst x) , snd x)
        base x = retEq (ΣPushout≃PushoutΣ (λ _ → tt) w F) (inr (fst x) , snd x)

        extended : cofib v → Susp A
        extended (inl tt) = north
        extended (inr z) = collapse z
        extended (push a i) = C.null (fst rim a) i

    module _ {X : Type₀} (n : ℕ) (w : S₊ (suc n) → X) (F : cofib w → Type₀) where
      private
        B = Σ X (F ∘ inr)

      abstract
        split' : F (inl tt) ≃ S¹ →
          Σ[ u ∈ (S₊ (suc n) → B) ] Σ[ v ∈ (S₊ (suc (suc n)) → cofib u) ]
          Σ[ e ∈ (cofib v ≃ Σ (cofib w) F) ]
            (((x : B) → fst e (inr (inr x)) ≡ (inr (fst x) , snd x)) ×
            (Σ[ r ∈ (cofib v → Susp (S₊ (suc n))) ] ((x : cofib u) → r (inr x) ≡ collapse x)))
        split' ch = C.u , v , equivalent , base , extended , λ _ → refl
          where
          open At w F ch

        split : F (inl tt) ≃ S¹ →
          Σ[ u ∈ (S₊ (suc n) → B) ] Σ[ v ∈ (S₊ (suc (suc n)) → cofib u) ]
          Σ[ e ∈ (cofib v ≃ Σ (cofib w) F) ]
            ((x : B) → fst e (inr (inr x)) ≡ (inr (fst x) , snd x))
        split ch = let u , v , e , p , _ = split' ch in u , v , e , p

-- Transport the two-cell decomposition along charts of the base
-- and the total space, including the previous stage.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.S1 using (S¹)
open BundleCell using (split')

Paired : {B R : Type₀} (n : ℕ) → (B → R) → Type₀
Paired {B} {R} n f =
  Σ[ u ∈ (S₊ (suc n) → B) ] Σ[ v ∈ (S₊ (suc (suc n)) → cofib u) ]
  Σ[ e ∈ (cofib v ≃ R) ]
    (((b : B) → fst e (inr (inr b)) ≡ f b) ×
     (Σ[ r ∈ (cofib v → Susp (S₊ (suc n))) ] ((x : cofib u) → r (inr x) ≡ collapse x)))

total-map : {X Y : Type₀} (i : X → Y) (F : Y → Type₀) → Σ X (F ∘ i) → Σ Y F
total-map i F (x , v) = i x , v

abstract
  rebase : {B R A : Type₀} (n : ℕ) (f : B → R)
    → Paired n f → (d : A ≃ B) → Paired n (f ∘ fst d)
  rebase n f p = EquivJ (λ _ d → Paired n (f ∘ fst d)) p

  post : {B R Y : Type₀} (n : ℕ) (f : B → R)
    → Paired n f → (d : R ≃ Y) → Paired n (fst d ∘ f)
  post n f (u , v , e , h , c) d = u , v , compEquiv e d , (λ b → cong (fst d) (h b)) , c

  step : {X Y : Type₀} (n : ℕ) (w : S₊ (suc n) → X)
    (e : cofib w ≃ Y) (i : X → Y) → ((x : X) → fst e (inr x) ≡ i x)
    → (F : Y → Type₀) → F (fst e (inl tt)) ≃ S¹ → Paired n (total-map i F)
  step n w e i h F ch =
    subst (λ j → Paired n (total-map j F)) (funExt h)
      (post n (total-map inr (F ∘ fst e)) (split' n w (F ∘ fst e) ch)
        (Σ-cong-equiv-fst {B = F} e))
