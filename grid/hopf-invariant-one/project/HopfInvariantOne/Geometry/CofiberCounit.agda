{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CofiberCounit where

-- Actual Cubical cofibers, with the nullhomotopy/glue retained throughout.
-- The final section constructs the one-fold loop/cofiber counit map.
-- Its full naturality for pointed arrow squares is a separate obligation;
-- the proved generic cofiber and connecting-map naturality below is not
-- silently substituted for that additional coherence statement.
-- Evaluation via adjunction is proved for every pointed map from the
-- cofiber.  Identifying its transported loop cone with the one formed
-- directly from an arbitrary supplied q/nullhomotopy remains explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙; Ω→const)

private
  variable
    ℓ : Level
    A B A' B' Z W : Type ℓ

-- The displayed path points from the cone apex to the image of f.
cofiber-extension : (f : A → B) (z : Z) (u : B → Z)
  → ((a : A) → z ≡ u (f a)) → cofib f → Z
cofiber-extension f z u h (inl tt) = z
cofiber-extension f z u h (inr b) = u b
cofiber-extension f z u h (push a i) = h a i

cofiber-extension∙ : (f : A → B) (z : Z) (u : B → Z)
  → ((a : A) → z ≡ u (f a)) → cofib∙ f →∙ (Z , z)
cofiber-extension∙ f z u h = cofiber-extension f z u h , refl

ConeData : (f : A → B) (X : Pointed ℓ) → Type _
ConeData {A = A} {B = B} f X = Σ[ u ∈ (B → X .fst) ]
  ((a : A) → pt X ≡ u (f a))

cone-to-map : (f : A → B) (X : Pointed ℓ)
  → ConeData f X → cofib∙ f →∙ X
cone-to-map f X (u , h) = cofiber-extension∙ f (pt X) u h

map-to-cone : (f : A → B) (X : Pointed ℓ)
  → (cofib∙ f →∙ X) → ConeData f X
map-to-cone f X F = (F .fst ∘ inr) ,
  (λ a → sym (F .snd) ∙ cong (F .fst) (push a))

cofiber-mapping-ret : (f : A → B) (X : Pointed ℓ) (c : ConeData f X)
  → map-to-cone f X (cone-to-map f X c) ≡ c
cofiber-mapping-ret f X (u , h) =
  ΣPathP (refl , funExt (λ a → sym (lUnit (h a))))

cofiber-mapping-sec : (f : A → B) (X : Pointed ℓ) (F : cofib∙ f →∙ X)
  → cone-to-map f X (map-to-cone f X F) ≡ F
cofiber-mapping-sec f X = →∙J
  (λ z F → cone-to-map f (X .fst , z) (map-to-cone f (X .fst , z) F) ≡ F)
  (λ F → ΣPathP
    ((funExt λ
      { (inl tt) → refl
      ; (inr b) → refl
      ; (push a j) → λ i → sym (lUnit (cong F (push a))) i j }) , refl))

-- Mapping out of the actual pointed cofiber, including the cone paths.
cofiberMappingIso : (f : A → B) (X : Pointed ℓ)
  → Iso (ConeData f X) (cofib∙ f →∙ X)
cofiberMappingIso f X = iso
  (cone-to-map f X) (map-to-cone f X)
  (cofiber-mapping-sec f X) (cofiber-mapping-ret f X)

-- Naturality includes every push path, not only the two point constructors.
extension-postcompose : (f : A → B) (z : Z) (u : B → Z)
  (h : (a : A) → z ≡ u (f a)) (v : Z → W)
  → v ∘ cofiber-extension f z u h
    ≡ cofiber-extension f (v z) (v ∘ u) (λ a → cong v (h a))
extension-postcompose f z u h v = funExt λ
  { (inl tt) → refl
  ; (inr b) → refl
  ; (push a i) → refl }

-- A specified square b f = g a induces the following specified cofiber map.
cofiber-map : (f : A → B) (g : A' → B')
  (a : A → A') (b : B → B')
  → ((x : A) → b (f x) ≡ g (a x)) → cofib f → cofib g
cofiber-map f g a b square = cofiber-extension f (inl tt) (inr ∘ b)
  (λ x → push (a x) ∙ cong inr (sym (square x)))

cofiber-map∙ : (f : A → B) (g : A' → B')
  (a : A → A') (b : B → B')
  → ((x : A) → b (f x) ≡ g (a x)) → cofib∙ f →∙ cofib∙ g
cofiber-map∙ f g a b square = cofiber-map f g a b square , refl

-- Mapping out after a specified square transports the actual nullhomotopy.
extension-after-cofiber-map : (f : A → B) (g : A' → B')
  (a : A → A') (b : B → B')
  (square : (x : A) → b (f x) ≡ g (a x))
  (z : Z) (u : B' → Z) (h : (x : A') → z ≡ u (g x))
  → cofiber-extension g z u h ∘ cofiber-map f g a b square
    ≡ cofiber-extension f z (u ∘ b)
      (λ x → h (a x) ∙ cong u (sym (square x)))
extension-after-cofiber-map f g a b square z u h = funExt λ
  { (inl tt) → refl
  ; (inr y) → refl
  ; (push x j) → λ i →
      cong-∙ (cofiber-extension g z u h)
        (push (a x)) (cong inr (sym (square x))) i j }

extension-after-cofiber-map∙ : (f : A → B) (g : A' → B')
  (a : A → A') (b : B → B')
  (square : (x : A) → b (f x) ≡ g (a x))
  (z : Z) (u : B' → Z) (h : (x : A') → z ≡ u (g x))
  → cofiber-extension∙ g z u h ∘∙ cofiber-map∙ f g a b square
    ≡ cofiber-extension∙ f z (u ∘ b)
      (λ x → h (a x) ∙ cong u (sym (square x)))
extension-after-cofiber-map∙ f g a b square z u h = ΣPathP
  (extension-after-cofiber-map f g a b square z u h , sym (rUnit refl))

connecting : (f : A → B) → cofib f → Susp A
connecting f = cofiber-extension f north (λ _ → south) merid

connecting∙ : (f : A → B) → cofib∙ f →∙ Susp∙ A
connecting∙ f = connecting f , refl

connecting-natural : (f : A → B) (g : A' → B')
  (a : A → A') (b : B → B')
  (square : (x : A) → b (f x) ≡ g (a x))
  → connecting g ∘ cofiber-map f g a b square
    ≡ suspFun a ∘ connecting f
connecting-natural f g a b square = funExt λ
  { (inl tt) → refl
  ; (inr y) → refl
  ; (push x j) → λ i →
      (cong-∙ (connecting g) (push (a x)) (cong inr (sym (square x)))
       ∙ sym (rUnit (merid (a x)))) i j }

connecting-natural∙ : (f : A → B) (g : A' → B')
  (a : A → A') (b : B → B')
  (square : (x : A) → b (f x) ≡ g (a x))
  → connecting∙ g ∘∙ cofiber-map∙ f g a b square
    ≡ suspFun∙ a ∘∙ connecting∙ f
connecting-natural∙ f g a b square =
  ΣPathP (connecting-natural f g a b square , refl)

-- Counit of the actual pointed suspension-loop adjunction.
counit : (X : Pointed ℓ) → Susp∙ (Ω X .fst) →∙ X
counit X = Iso.fun ΩSuspAdjointIso (idfun∙ (Ω X))

counit-natural : {X Y : Pointed ℓ} (f : X →∙ Y)
  → f ∘∙ counit X ≡ counit Y ∘∙ suspFun∙ (Ω→ f .fst)
counit-natural {X = X} {Y = Y} = →∙J
  (λ y f → f ∘∙ counit X ≡ counit (Y .fst , y) ∘∙ suspFun∙ (Ω→ f .fst))
  (λ F → ΣPathP
    ((funExt λ
      { north → refl
      ; south → refl
      ; (merid p j) → λ i → rUnit (cong F p) i j }) , refl))

adjoint-postcompose : {X Y Z : Pointed ℓ}
  (u : X →∙ Ω Y) (v : Y →∙ Z)
  → v ∘∙ Iso.fun ΩSuspAdjointIso u
    ≡ Iso.fun ΩSuspAdjointIso (Ω→ v ∘∙ u)
adjoint-postcompose {X = X} {Y = Y} {Z = Z} u = →∙J
  (λ z v → v ∘∙ Iso.fun ΩSuspAdjointIso u
    ≡ Iso.fun ΩSuspAdjointIso (Ω→ v ∘∙ u))
  (λ V → ΣPathP
    ((funExt λ
      { north → refl
      ; south → refl
      ; (merid x j) → λ i → rUnit (cong V (u .fst x)) i j }) , sym (rUnit refl)))

adjoint-as-counit : {X Y : Pointed ℓ} (u : X →∙ Ω Y)
  → Iso.fun ΩSuspAdjointIso u ≡ counit Y ∘∙ suspFun∙ (u .fst)
adjoint-as-counit u = ΣPathP
  ((funExt λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

-- The based component of a specified nullhomotopy determines its value
-- at the source basepoint.  This uses the supplied square, not a fresh
-- choice of a nullhomotopy of the underlying function.
nullhomotopy-at-basepoint : {X Y : Pointed ℓ} (u : X →∙ Y)
  (h : u ≡ const∙ X Y)
  → (λ i → h i .fst (pt X)) ≡ u .snd
nullhomotopy-at-basepoint u h = rUnit _
  ∙ Square→compPath (λ i j → h i .snd j) ∙ sym (rUnit _)

module PointedArrow {A B : Pointed ℓ} (f : A →∙ B) where

  Cofiber : Pointed ℓ
  Cofiber = cofib∙ (f .fst)

  quotient : B →∙ Cofiber
  quotient .fst = inr
  quotient .snd = cong inr (sym (f .snd)) ∙ sym (push (pt A))

  -- The correction in constantPointed≡ is intentional: this is an equality
  -- of pointed maps, including the basepoint component.  It defines the
  -- specified canonical nullhomotopy used in the looped construction.
  quotient-null : quotient ∘∙ f ≡ const∙ A Cofiber
  quotient-null = constantPointed≡ (quotient ∘∙ f)
    (funExt (λ a → sym (push a)))

  looped-null : Ω→ quotient ∘∙ Ω→ f ≡ const∙ (Ω A) (Ω Cofiber)
  looped-null = sym (Ω→∘∙ quotient f)
    ∙ cong Ω→ quotient-null ∙ Ω→const

  loop-cofiber-map : cofib∙ (Ω→ f .fst) →∙ Ω Cofiber
  loop-cofiber-map = cofiber-extension∙ (Ω→ f .fst) refl (Ω→ quotient .fst)
    (λ p i → looped-null (~ i) .fst p)

  omega : Susp∙ (cofib (Ω→ f .fst)) →∙ Cofiber
  omega = Iso.fun ΩSuspAdjointIso loop-cofiber-map

  omega-north : omega .fst north ≡ inl tt
  omega-north = refl

  omega-south : omega .fst south ≡ inl tt
  omega-south = refl

  omega-meridian : (x : cofib (Ω→ f .fst))
    → cong (omega .fst) (merid x) ≡ loop-cofiber-map .fst x
  omega-meridian x = refl

  -- Explicit second-dimensional computation: this records the overlap glue.
  omega-glue : (p : Ω A .fst)
    → cong (λ x → cong (omega .fst) (merid x)) (push p)
      ≡ (λ i → looped-null (~ i) .fst p)
  omega-glue p = refl

  -- Restriction along the suspended quotient's codomain inclusion.
  omega-over-codomain : omega ∘∙ suspFun∙ inr
    ≡ counit Cofiber ∘∙ suspFun∙ (Ω→ quotient .fst)
  omega-over-codomain = ΣPathP
    ((funExt λ { north → refl ; south → refl ; (merid p i) → refl }) , refl)

  looped-evaluation : {P : Pointed ℓ} (p : Cofiber →∙ P)
    → cofib∙ (Ω→ f .fst) →∙ Ω P
  looped-evaluation p = Ω→ p ∘∙ loop-cofiber-map

  looped-evaluation-codomain : {P : Pointed ℓ} (p : Cofiber →∙ P)
    (b : Ω B .fst)
    → looped-evaluation p .fst (inr b)
      ≡ Ω→ p .fst (Ω→ quotient .fst b)
  looped-evaluation-codomain p b = refl

  looped-evaluation-glue : {P : Pointed ℓ} (p : Cofiber →∙ P)
    (a : Ω A .fst)
    → cong (looped-evaluation p .fst) (push a)
      ≡ cong (Ω→ p .fst) (λ i → looped-null (~ i) .fst a)
  looped-evaluation-glue p a = refl

  evaluation-via-adjunction : {P : Pointed ℓ} (p : Cofiber →∙ P)
    → p ∘∙ omega ≡ counit P ∘∙ suspFun∙ (looped-evaluation p .fst)
  evaluation-via-adjunction p =
    adjoint-postcompose loop-cofiber-map p ∙ adjoint-as-counit (looped-evaluation p)

  specified-extension : {P : Pointed ℓ} (q : B →∙ P)
    → q ∘∙ f ≡ const∙ A P → Cofiber →∙ P
  specified-extension {P = P} q h =
    cofiber-extension∙ (f .fst) (pt P) (q .fst)
      (λ a i → h (~ i) .fst a)

  -- The extension restricts to q as a pointed map, including the
  -- nontrivial point path of the cofiber quotient.
  specified-extension-codomain : {P : Pointed ℓ} (q : B →∙ P)
    (h : q ∘∙ f ≡ const∙ A P)
    → specified-extension q h ∘∙ quotient ≡ q
  specified-extension-codomain q h = ΣPathP (refl ,
    sym (rUnit _)
    ∙ cong-∙ (specified-extension q h .fst)
        (cong inr (sym (f .snd))) (sym (push (pt A)))
    ∙ cong (sym (cong (q .fst) (f .snd)) ∙_)
        (nullhomotopy-at-basepoint (q ∘∙ f) h)
    ∙ assoc (sym (cong (q .fst) (f .snd)))
        (cong (q .fst) (f .snd)) (q .snd)
    ∙ cong (_∙ q .snd) (lCancel (cong (q .fst) (f .snd)))
    ∙ sym (lUnit (q .snd)))

  looped-evaluation-specified-codomain : {P : Pointed ℓ} (q : B →∙ P)
    (h : q ∘∙ f ≡ const∙ A P)
    → (looped-evaluation (specified-extension q h) .fst ∘ inr)
      ≡ Ω→ q .fst
  looped-evaluation-specified-codomain q h = cong fst
    (sym (Ω→∘∙ (specified-extension q h) quotient)
      ∙ cong Ω→ (specified-extension-codomain q h))

  -- This theorem retains the supplied nullhomotopy in specified-extension.
  -- Its RHS has the transported loop cone described by the two preceding
  -- computations; equality with the separately constructed Ωq/Ωh cone
  -- is not asserted here.
  evaluation-for-nullhomotopy : {P : Pointed ℓ} (q : B →∙ P)
    (h : q ∘∙ f ≡ const∙ A P)
    → specified-extension q h ∘∙ omega
      ≡ counit P ∘∙ suspFun∙ (looped-evaluation (specified-extension q h) .fst)
  evaluation-for-nullhomotopy q h = evaluation-via-adjunction (specified-extension q h)
