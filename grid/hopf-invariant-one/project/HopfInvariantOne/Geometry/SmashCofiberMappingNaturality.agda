{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberMappingNaturality where

-- Target naturality of the actual untruncated smash/cofiber mapping Iso.
-- The complete normalized cone data, including its nullhomotopy and
-- all smash glue coherence, is preserved for arbitrary pointed targets.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashNaturality as SmashNatural
import HopfInvariantOne.Geometry.SmashCofiber as Comparison
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.CofiberCounit as Cof

private variable ℓ : Level

curry-postcompose : {A B Z W : Pointed ℓ}
  (v : Z →∙ W) (u : A ⋀∙ B →∙ Z)
  → Iso.inv (Smash.adjunctionIso A B W) (v ∘∙ u)
    ≡ post∘∙ B v ∘∙ Iso.inv (Smash.adjunctionIso A B Z) u
curry-postcompose {A = A} {B = B} {Z = Z} {W = W} v u =
  cong (Iso.inv target)
    (cong (v ∘∙_) (sym (Iso.sec source u))
      ∙ SmashNatural.uncurry-postcompose v (Iso.inv source u))
  ∙ Iso.ret target (post∘∙ B v ∘∙ Iso.inv source u)
  where
  source = Smash.adjunctionIso A B Z
  target = Smash.adjunctionIso A B W

cone-extraction-postcompose : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (v : Z →∙ W) (u : cofib∙ (f .fst) →∙ Z)
  → Iso.inv (Cone.pointedConeMappingIso f W) (v ∘∙ u)
    ≡ Cone.pointed-cone-postcompose f v
        (Iso.inv (Cone.pointedConeMappingIso f Z) u)
cone-extraction-postcompose {Z = Z} {W = W} f v u =
  cong (Iso.inv target)
    (cong (v ∘∙_) (sym (Iso.sec source u))
      ∙ Cone.pointed-cone-extension-natural f v (Iso.inv source u))
  ∙ Iso.ret target (Cone.pointed-cone-postcompose f v (Iso.inv source u))
  where
  source = Cone.pointedConeMappingIso f Z
  target = Cone.pointedConeMappingIso f W

cone-smash-postcompose-codomain : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (v : Z →∙ W)
  (c : Cone.PointedCone f (B →∙ Z ∙))
  → Iso.fun (Comparison.coneSmashIso f B W)
      (Cone.pointed-cone-postcompose f (post∘∙ B v) c) .fst
    ≡ Cone.pointed-cone-postcompose (f ⋀→∙ idfun∙ B) v
        (Iso.fun (Comparison.coneSmashIso f B Z) c) .fst
cone-smash-postcompose-codomain f B v c =
  cong Smash.uncurry (Cone.postcompose-cone-codomain f (post∘∙ B v) c)
  ∙ sym (SmashNatural.uncurry-postcompose v (c .fst))
  ∙ sym (Cone.postcompose-cone-codomain (f ⋀→∙ idfun∙ B) v
      (Iso.fun (Comparison.coneSmashIso f B _) c))

-- This assembly lemma takes equality of the FULL transformed cone data.
-- It is instantiated by the unconditional cone-smash-postcompose proof
-- below; codomain equality alone is insufficient.
mapping-postcompose-from-cone-square : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (v : Z →∙ W)
  (cone-square : (c : Cone.PointedCone f (B →∙ Z ∙))
    → Iso.fun (Comparison.coneSmashIso f B W)
        (Cone.pointed-cone-postcompose f (post∘∙ B v) c)
      ≡ Cone.pointed-cone-postcompose (f ⋀→∙ idfun∙ B) v
          (Iso.fun (Comparison.coneSmashIso f B Z) c))
  (u : cofib∙ (f .fst) ⋀∙ B →∙ Z)
  → Iso.fun (Comparison.cofiberSmashMappingIso f B W) (v ∘∙ u)
    ≡ v ∘∙ Iso.fun (Comparison.cofiberSmashMappingIso f B Z) u
mapping-postcompose-from-cone-square {Z = Z} {W = W} f B v cone-square u =
  cong (λ t → extension (transform (extract t))) (curry-postcompose v u)
  ∙ cong (λ c → extension (transform c))
      (cone-extraction-postcompose f (post∘∙ B v) curried)
  ∙ cong extension (cone-square cone)
  ∙ sym (Cone.pointed-cone-extension-natural (f ⋀→∙ idfun∙ B) v
      (Iso.fun (Comparison.coneSmashIso f B Z) cone))
  where
  curried = Iso.inv (Smash.adjunctionIso (cofib∙ (f .fst)) B Z) u
  cone = Iso.inv (Cone.pointedConeMappingIso f (B →∙ Z ∙)) curried
  extract = Iso.inv (Cone.pointedConeMappingIso f (B →∙ W ∙))
  transform = Iso.fun (Comparison.coneSmashIso f B W)
  extension = Iso.fun (Cone.pointedConeMappingIso (f ⋀→∙ idfun∙ B) W)


-- A loop at the constant POINTED map is exactly a pointed map into
-- the target loop space; both point coherences are transposed literally.
constant-loop-map : {S Z : Pointed ℓ}
  → (const∙ S Z ≡ const∙ S Z) → S →∙ Ω Z
constant-loop-map loop .fst x i = loop i .fst x
constant-loop-map loop .snd j i = loop i .snd j

constant-map-loop : {S Z : Pointed ℓ}
  → (S →∙ Ω Z) → const∙ S Z ≡ const∙ S Z
constant-map-loop q i .fst x = q .fst x i
constant-map-loop q i .snd j = q .snd j i

-- Crucially, the homogeneous target is ΩZ, not Z.  Thus the given core
-- calculation detects the whole loop of pointed maps, including all
-- smash glues and the based square, for an arbitrary pointed Z.
smash-constant-loop-zero : {A B Z : Pointed ℓ}
  (loop : const∙ (A ⋀∙ B) Z ≡ const∙ (A ⋀∙ B) Z)
  → ((a : typ A) (b : typ B)
      → cong (λ q → q .fst (inr (a , b))) loop ≡ refl)
  → loop ≡ refl
smash-constant-loop-zero {A = A} {B = B} {Z = Z} loop core =
  cong constant-map-loop
    (⋀→∙Homogeneous≡ (isHomogeneousPath (typ Z) refl) core)

smash-null-square-from-core : {A B Z : Pointed ℓ}
  {u v : A ⋀∙ B →∙ Z} (p : u ≡ v)
  (h : u ≡ const∙ (A ⋀∙ B) Z) (k : v ≡ const∙ (A ⋀∙ B) Z)
  → ((a : typ A) (b : typ B)
      → cong (λ q → q .fst (inr (a , b))) h
        ≡ cong (λ q → q .fst (inr (a , b))) p
          ∙ cong (λ q → q .fst (inr (a , b))) k)
  → PathP (λ i → p i ≡ const∙ (A ⋀∙ B) Z) h k
smash-null-square-from-core {A = A} {B = B} {Z = Z} p h k core =
  compPath→Square (right-equal ∙ rUnit h)
  where
  loop-zero : sym h ∙ (p ∙ k) ≡ refl
  loop-zero = smash-constant-loop-zero (sym h ∙ (p ∙ k)) λ a b →
    cong-∙ (λ q → q .fst (inr (a , b))) (sym h) (p ∙ k)
    ∙ cong (sym (cong (λ q → q .fst (inr (a , b))) h) ∙_)
        (cong-∙ (λ q → q .fst (inr (a , b))) p k ∙ sym (core a b))
    ∙ lCancel (cong (λ q → q .fst (inr (a , b))) h)

  right-equal : p ∙ k ≡ h
  right-equal = lUnit (p ∙ k)
    ∙ cong (_∙ (p ∙ k)) (sym (rCancel h))
    ∙ sym (assoc h (sym h) (p ∙ k))
    ∙ cong (h ∙_) loop-zero
    ∙ sym (rUnit h)

cone-smash-path-from-core : {A A' B Z : Pointed ℓ}
  (f : A →∙ A')
  (c d : Cone.PointedCone (f ⋀→∙ idfun∙ B) Z)
  (p : c .fst ≡ d .fst)
  → ((a : typ A) (b : typ B)
      → cong (λ q → q .fst (inr (a , b))) (c .snd)
        ≡ cong (λ q → q .fst (inr (f .fst a , b))) p
          ∙ cong (λ q → q .fst (inr (a , b))) (d .snd))
  → c ≡ d
cone-smash-path-from-core {B = B} f c d p core = ΣPathP
  (p , smash-null-square-from-core (cong (_∘∙ (f ⋀→∙ idfun∙ B)) p)
    (c .snd) (d .snd) core)

private
  loops-zero : {T : Type ℓ} {t : T} {p q : t ≡ t}
    → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
  loops-zero p-zero q-zero = cong₂ _∙_ p-zero q-zero ∙ sym (rUnit refl)


uncurry-constant-core : (A B Z : Pointed ℓ) (a : typ A) (b : typ B)
  → cong (λ q → q .fst (inr (a , b))) (Smash.uncurry-constant A B Z) ≡ refl
uncurry-constant-core A B Z a b = refl

uncurry-precompose-strict-computation : {A B Z : Pointed ℓ} {T : Type ℓ}
  (f : typ A → T) (q : (T , f (pt A)) →∙ (B →∙ Z ∙))
  → Smash.uncurry-precompose (f , refl) q
    ≡ cong (Smash.uncurry q ∘∙_) (Smash.strict-smash-agrees {A = A} {B = B} f)
      ∙ Smash.uncurry-strict-precompose {A = A} {B = B} {C = Z} f q
      ∙ cong (Smash.uncurry {A = A} {B = B} {C = Z}) (ΣPathP (refl , lUnit (q .snd)))
uncurry-precompose-strict-computation {A = A} {B = B} {Z = Z} {T = T} f q =
  cong (λ e → e q) (JRefl
    (λ t p → (u : (T , t) →∙ (B →∙ Z ∙))
      → Smash.uncurry u ∘∙ ((f , p) ⋀→∙ idfun∙ B) ≡ Smash.uncurry (u ∘∙ (f , p)))
    (λ u → cong (Smash.uncurry u ∘∙_) (Smash.strict-smash-agrees {A = A} {B = B} f)
      ∙ Smash.uncurry-strict-precompose {A = A} {B = B} {C = Z} f u
      ∙ cong (Smash.uncurry {A = A} {B = B} {C = Z}) (ΣPathP (refl , lUnit (u .snd)))))

uncurry-postcompose-strict-computation : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ Z → T) (q : A →∙ (B →∙ Z ∙))
  → SmashNatural.uncurry-postcompose (v , refl) q
    ≡ SmashNatural.postcompose-strict {A = A} {B = B} {C = Z} v q
uncurry-postcompose-strict-computation {A = A} {B = B} {Z = Z} {T = T} v q =
  cong (λ e → e q) (JRefl
    (λ t p → (u : A →∙ (B →∙ Z ∙))
      → (v , p) ∘∙ Smash.uncurry u ≡ Smash.uncurry (post∘∙ B (v , p) ∘∙ u))
    (λ u → SmashNatural.postcompose-strict {A = A} {B = B} {C = Z} v u))

strict-precompose-core : {A B Z : Pointed ℓ} {T : Type ℓ}
  (f : typ A → T) (q : (T , f (pt A)) →∙ (B →∙ Z ∙))
  (a : typ A) (b : typ B)
  → cong (λ r → r .fst (inr (a , b)))
      (cong (Smash.uncurry q ∘∙_) (Smash.strict-smash-agrees {A = A} {B = B} f)
        ∙ Smash.uncurry-strict-precompose {A = A} {B = B} {C = Z} f q
        ∙ cong (Smash.uncurry {A = A} {B = B} {C = Z}) (ΣPathP (refl , lUnit (q .snd))))
    ≡ refl
strict-precompose-core {A = A} {B = B} {Z = Z} f q a b =
  cong-∙ ev p₁ (p₂ ∙ p₃) ∙ loops-zero refl
    (cong-∙ ev p₂ p₃ ∙ loops-zero refl refl)
  where
  ev : (A ⋀∙ B →∙ Z) → typ Z
  ev r = r .fst (inr (a , b))
  p₁ = cong (Smash.uncurry q ∘∙_) (Smash.strict-smash-agrees {A = A} {B = B} f)
  p₂ = Smash.uncurry-strict-precompose {A = A} {B = B} {C = Z} f q
  p₃ = cong (Smash.uncurry {A = A} {B = B} {C = Z}) (ΣPathP (refl , lUnit (q .snd)))

uncurry-precompose-core : {A A' B Z : Pointed ℓ}
  (f : A →∙ A') (q : A' →∙ (B →∙ Z ∙)) (a : typ A) (b : typ B)
  → cong (λ r → r .fst (inr (a , b))) (Smash.uncurry-precompose f q) ≡ refl
uncurry-precompose-core {A = A} {A' = A'} {B = B} {Z = Z} = →∙J
  (λ a' f → (q : (typ A' , a') →∙ (B →∙ Z ∙)) (a : typ A) (b : typ B)
    → cong (λ r → r .fst (inr (a , b))) (Smash.uncurry-precompose f q) ≡ refl)
  (λ f q a b →
    cong (cong (λ r → r .fst (inr (a , b))))
      (uncurry-precompose-strict-computation f q)
      ∙ strict-precompose-core f q a b)

uncurry-postcompose-core : {A B Z W : Pointed ℓ}
  (v : Z →∙ W) (q : A →∙ (B →∙ Z ∙)) (a : typ A) (b : typ B)
  → cong (λ r → r .fst (inr (a , b))) (SmashNatural.uncurry-postcompose v q) ≡ refl
uncurry-postcompose-core {A = A} {B = B} {Z = Z} {W = W} = →∙J
  (λ w v → (q : A →∙ (B →∙ Z ∙)) (a : typ A) (b : typ B)
    → cong (λ r → r .fst (inr (a , b))) (SmashNatural.uncurry-postcompose v q) ≡ refl)
  (λ v q a b → cong (cong (λ r → r .fst (inr (a , b))))
    (uncurry-postcompose-strict-computation v q))

postcompose-cone-null-at : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (v : Z →∙ W) (c : Cone.PointedCone f Z) (a : typ A)
  → cong (λ r → r .fst a) (Cone.pointed-cone-postcompose f v c .snd)
    ≡ cong (v .fst) (cong (λ r → r .fst a) (c .snd)) ∙ v .snd
postcompose-cone-null-at f v c a = symDistr (sym (v .snd))
  (cong (v .fst) (sym (cong (λ r → r .fst a) (c .snd))))

cone-smash-null-core : {A A' Z : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (c : Cone.PointedCone f (B →∙ Z ∙))
  (a : typ A) (b : typ B)
  → cong (λ r → r .fst (inr (a , b))) (Iso.fun (Comparison.coneSmashIso f B Z) c .snd)
    ≡ cong (λ r → r .fst a .fst b) (c .snd)
cone-smash-null-core {A = A} {Z = Z} f B c a b =
  cong-∙ ev (Smash.uncurry-precompose f (c .fst) ∙ cong Smash.uncurry (c .snd))
    (Smash.uncurry-constant A B Z)
  ∙ cong₂ _∙_
      (cong-∙ ev (Smash.uncurry-precompose f (c .fst)) (cong Smash.uncurry (c .snd))
        ∙ cong (_∙ cong (λ r → r .fst a .fst b) (c .snd)) (uncurry-precompose-core f (c .fst) a b)
        ∙ sym (lUnit (cong (λ r → r .fst a .fst b) (c .snd))))
      (uncurry-constant-core A B Z a b)
  ∙ sym (rUnit (cong (λ r → r .fst a .fst b) (c .snd)))
  where
  ev : (A ⋀∙ B →∙ Z) → typ Z
  ev r = r .fst (inr (a , b))



cofiber-section-at : {A A' : Type ℓ} (f : A → A') (Z : Pointed ℓ)
  (u : cofib∙ f →∙ Z) (b : A')
  → cong (λ r → r .fst (inr b)) (Cof.cofiber-mapping-sec f Z u) ≡ refl
cofiber-section-at f Z = →∙J
  (λ z u → (b : _) → cong (λ r → r .fst (inr b))
    (Cof.cofiber-mapping-sec f (typ Z , z) u) ≡ refl)
  (λ u b → cong (cong (λ r → r .fst (inr b)))
    (JRefl (λ z p → Cof.cone-to-map f (typ Z , z)
      (Cof.map-to-cone f (typ Z , z) (u , p)) ≡ (u , p)) _))

cone-extension-natural-at : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (v : Z →∙ W) (c : Cone.PointedCone f Z) (b : typ A')
  → cong (λ r → r .fst (inr b)) (Cone.pointed-cone-extension-natural f v c) ≡ refl
cone-extension-natural-at {Z = Z} {W = W} f v (q , h) b =
  cong-∙ ev (sym (Cof.cofiber-mapping-sec (f .fst) W composed))
    (cong (Cof.cone-to-map (f .fst) W) raw-path)
  ∙ loops-zero (cong sym (cofiber-section-at (f .fst) W composed b)) refl
  where
  extension = Cof.PointedArrow.specified-extension f q h
  composed = v ∘∙ extension
  ev : (cofib∙ (f .fst) →∙ W) → typ W
  ev r = r .fst (inr b)
  raw-path : Cof.map-to-cone (f .fst) W composed
    ≡ Cone.raw-cone-postcompose f v (Cone.forget-pointed-cone f Z (q , h))
  raw-path = ΣPathP (refl , funExt λ a →
    cong (λ p → sym p ∙ cong (v .fst) (λ i → h (~ i) .fst a))
      (sym (lUnit (v .snd))))

postcompose-cone-codomain-at : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (v : Z →∙ W) (c : Cone.PointedCone f Z) (b : typ A')
  → cong (λ r → r .fst b) (Cone.postcompose-cone-codomain f v c) ≡ refl
postcompose-cone-codomain-at {Z = Z} {W = W} f v c b =
  cong-∙ ev p₁ (p₂ ∙ p₃ ∙ p₄)
  ∙ loops-zero refl
      (cong-∙ ev p₂ (p₃ ∙ p₄)
        ∙ loops-zero (cong sym (cone-extension-natural-at f v c b))
            (cong-∙ ev p₃ p₄ ∙ loops-zero refl refl))
  where
  post = Cone.pointed-cone-postcompose f v c
  extension = Iso.fun (Cone.pointedConeMappingIso f Z) c
  ev : ( _ →∙ W) → typ W
  ev r = r .fst b
  p₁ = sym (Cof.PointedArrow.specified-extension-codomain f (post .fst) (post .snd))
  p₂ = cong (_∘∙ Cof.PointedArrow.quotient f)
    (sym (Cone.pointed-cone-extension-natural f v c))
  p₃ = ∘∙-assoc v extension (Cof.PointedArrow.quotient f)
  p₄ = cong (v ∘∙_) (Cof.PointedArrow.specified-extension-codomain f (c .fst) (c .snd))

cone-smash-postcompose-codomain-core : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (v : Z →∙ W)
  (c : Cone.PointedCone f (B →∙ Z ∙)) (a' : typ A') (b : typ B)
  → cong (λ q → q .fst (inr (a' , b))) (cone-smash-postcompose-codomain f B v c) ≡ refl
cone-smash-postcompose-codomain-core {A' = A'} {Z = Z} {W = W} f B v c a' b =
  cong-∙ ev p₁ (p₂ ∙ p₃)
  ∙ loops-zero
      (cong (cong (λ q → q .fst b)) (postcompose-cone-codomain-at f (post∘∙ B v) c a'))
      (cong-∙ ev p₂ p₃ ∙ loops-zero
        (cong sym (uncurry-postcompose-core v (c .fst) a' b))
        (cong sym (postcompose-cone-codomain-at (f ⋀→∙ idfun∙ B) v
          (Iso.fun (Comparison.coneSmashIso f B Z) c) (inr (a' , b)))))
  where
  ev : (A' ⋀∙ B →∙ W) → typ W
  ev q = q .fst (inr (a' , b))
  p₁ = cong Smash.uncurry (Cone.postcompose-cone-codomain f (post∘∙ B v) c)
  p₂ = sym (SmashNatural.uncurry-postcompose v (c .fst))
  p₃ = sym (Cone.postcompose-cone-codomain (f ⋀→∙ idfun∙ B) v
    (Iso.fun (Comparison.coneSmashIso f B Z) c))

postcompose-mapping-cone-null-core : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (v : Z →∙ W)
  (c : Cone.PointedCone f (B →∙ Z ∙)) (a : typ A) (b : typ B)
  → cong (λ q → q .fst a .fst b)
      (Cone.pointed-cone-postcompose f (post∘∙ B v) c .snd)
    ≡ cong (v .fst) (cong (λ q → q .fst a .fst b) (c .snd)) ∙ v .snd
postcompose-mapping-cone-null-core f B v c a b =
  cong (cong (λ q → q .fst b)) (postcompose-cone-null-at f (post∘∙ B v) c a)
  ∙ cong-∙ (λ q → q .fst b)
      (cong (post∘∙ B v .fst) (cong (λ q → q .fst a) (c .snd)))
      (post∘∙ B v .snd)

-- Actual full cone naturality: the normalized based fields and the
-- entire supplied nullhomotopy are both retained.  The core detector
-- above supplies the higher smash-glue compatibility in the loop type.
cone-smash-postcompose : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (v : Z →∙ W)
  (c : Cone.PointedCone f (B →∙ Z ∙))
  → Iso.fun (Comparison.coneSmashIso f B W)
      (Cone.pointed-cone-postcompose f (post∘∙ B v) c)
    ≡ Cone.pointed-cone-postcompose (f ⋀→∙ idfun∙ B) v
        (Iso.fun (Comparison.coneSmashIso f B Z) c)
cone-smash-postcompose {A = A} {A' = A'} {Z = Z} {W = W} f B v c =
  cone-smash-path-from-core f left right (cone-smash-postcompose-codomain f B v c) core
  where
  transformed = Iso.fun (Comparison.coneSmashIso f B Z) c
  post = Cone.pointed-cone-postcompose f (post∘∙ B v) c
  left = Iso.fun (Comparison.coneSmashIso f B W) post
  right = Cone.pointed-cone-postcompose (f ⋀→∙ idfun∙ B) v transformed

  core : (a : typ A) (b : typ B)
    → cong (λ q → q .fst (inr (a , b))) (left .snd)
      ≡ cong (λ q → q .fst (inr (f .fst a , b)))
          (cone-smash-postcompose-codomain f B v c)
        ∙ cong (λ q → q .fst (inr (a , b))) (right .snd)
  core a b =
    cone-smash-null-core f B post a b
    ∙ postcompose-mapping-cone-null-core f B v c a b
    ∙ sym (postcompose-cone-null-at (f ⋀→∙ idfun∙ B) v transformed (inr (a , b))
        ∙ cong (λ p → cong (v .fst) p ∙ v .snd) (cone-smash-null-core f B c a b))
    ∙ lUnit (cong (λ q → q .fst (inr (a , b))) (right .snd))
    ∙ cong (_∙ cong (λ q → q .fst (inr (a , b))) (right .snd))
        (sym (cone-smash-postcompose-codomain-core f B v c (f .fst a) b))

cofiber-smash-postcompose : {A A' Z W : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) (v : Z →∙ W)
  (u : cofib∙ (f .fst) ⋀∙ B →∙ Z)
  → Iso.fun (Comparison.cofiberSmashMappingIso f B W) (v ∘∙ u)
    ≡ v ∘∙ Iso.fun (Comparison.cofiberSmashMappingIso f B Z) u
cofiber-smash-postcompose f B v = mapping-postcompose-from-cone-square f B v
  (cone-smash-postcompose f B v)
