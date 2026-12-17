{-# OPTIONS --safe --cubical --guardedness #-}
module WordSections where

private
  module SectionComparison where
    -- For maps between variable fibres, a comparison on all sections
    -- need not detect components. It does detect the second loop spaces.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
    open import Cubical.Foundations.Isomorphism using (Iso; iso; invIso)
    open import Cubical.Foundations.Equiv using (fiber; isEquiv; equiv-proof)
    open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
    open import Cubical.Functions.Embedding using (PathP≡fibCong)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnected)
    import SectionDescent as D

    module Over {B : Type₀} (c : isConnected 3 B) where
      private
        loops : (n : ℕ) (X : B → Pointed₀) → ((x : B) → isOfHLevel (suc n) (typ (X x))) →
          isContr ((x : B) → typ (X x)) → (x : B) → isContr (typ (Ω (X x)))
        loops zero X h a x = isProp→isContrPath (h x) _ _
        loops (suc n) X h a = D.all-fibres c _ sets all
          where
          b : (x : B) → typ (X x)
          b x = pt (X x)
          all : isContr ((x : B) → typ (Ω (X x)))
          all = isOfHLevelRetractFromIso 0 (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl))
            (isContr→isContrPath a b b)
          sets : (x : B) → isSet (typ (Ω (X x)))
          sets x = D.homogeneous-set (Ω (X x)) (isHomogeneousPath _ _)
            (loops n (λ z → Ω (X z)) (λ z → h z _ _) all x)

      module For (U V : B → Type₀) (f : (x : B) → U x → V x) where
        sections : ((x : B) → U x) → ((x : B) → V x)
        sections s x = f x (s x)

        abstract
          twice : (n : ℕ) → ((x : B) → isOfHLevel (suc n) (U x))
            → ((x : B) → isOfHLevel (suc n) (V x))
            → isEquiv sections → (s : (x : B) → U x) → (x : B)
            → isEquiv (cong {x = refl} {y = refl} (cong {x = s x} {y = s x} (f x)))
          equiv-proof (twice n u v e s x) p = subst isContr
            (PathP≡fibCong {w = refl} {x = refl} {f = g} p)
            (isOfHLevelPathP' 0 (isContr→isProp
              (subst (λ z → isContr (fiber g z)) p base)) _ _)
            where
            F : B → Pointed₀
            F z = fiber (f z) (f z (s z)) , (s z , refl)
            g : (s x ≡ s x) → f x (s x) ≡ f x (s x)
            g = cong {x = s x} {y = s x} (f x)
            all : isContr ((z : B) → typ (F z))
            all = isOfHLevelRetractFromIso 0 (iso
              (λ t → (λ z → fst (t z)) , funExt λ z → snd (t z))
              (λ r z → fst r z , funExt⁻ (snd r) z) (λ _ → refl) (λ _ → refl))
              (equiv-proof e (sections s))
            base : isContr (fiber g refl)
            base = subst isContr (PathP≡fibCong {w = s x} {x = s x} {f = f x} refl)
              (loops n F (λ z → isOfHLevelΣ (suc n) (u z)
                (λ _ → isOfHLevelPath (suc n) (v z) _ _)) all x)

-- A section of D is a family of nullhomotopies of the diagonal
-- evaluation map. At the empty word its value is an arbitrary loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathIsoPathΣ; Σ-cong-equiv-snd)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)

module On (B Y : Pointed₀) (c : isConnected 3 (typ B)) (T : Type₀)
  (eval : T → B →∙ Y) where
  private
    b = pt B
    y = pt Y

  D : typ B → Type₀
  D x = Σ[ t ∈ T ] fst (eval t) x ≡ y

  P : typ B → Type₀
  P x = (b ≡ x) → y ≡ y

  read : (x : typ B) → D x → P x
  read x (t , p) u = sym p ∙ (sym (cong (fst (eval t)) u) ∙ snd (eval t))

  compare : (typ B → T) → B →∙ Y
  fst (compare t) x = fst (eval (t x)) x
  snd (compare t) = snd (eval (t b))

  module S = SectionComparison.Over.For c D P read

  private
    ev : ((x : typ B) → P x) → y ≡ y
    ev s = s b refl

    at-point : isEquiv ev
    at-point = isoToIsEquiv (iso ev (λ r _ _ → r) (λ _ → refl)
      λ f → funExt λ x → funExt λ u i → f (u i) (λ j → u (i ∧ j)))

    module At (z : y ≡ y) where
      constant : B →∙ Y
      constant = (λ _ → y) , z

      item : (t : typ B → T) → Type₀
      item t = Σ[ p ∈ fst (compare t) ≡ fst constant ] PathP (λ i → p i b ≡ y) (snd (compare t)) z

      actual : (t : typ B → T) → Type₀
      actual t = Σ[ p ∈ fst (compare t) ≡ fst constant ]
        read b (t b , funExt⁻ p b) refl ≡ z

      same : (t : typ B → T) → item t ≡ actual t
      same t = cong (Σ _) (funExt λ p → PathP≡doubleCompPathˡ (funExt⁻ p b) (snd (compare t)) z refl
        ∙ cong (_≡ z) (doubleCompPath≡compPath (sym (funExt⁻ p b)) (snd (compare t)) refl
          ∙ cong (sym (funExt⁻ p b) ∙_) (sym (rUnit _) ∙ lUnit _)))

      join : Iso (Σ (typ B → T) actual) (fiber (ev ∘ S.sections) z)
      Iso.fun join (t , p , q) = (λ x → t x , funExt⁻ p x) , q
      Iso.inv join (s , q) = (λ x → fst (s x)) , funExt (λ x → snd (s x)) , q
      Iso.sec join _ = refl
      Iso.ret join _ = refl

      global : Iso (Σ (typ B → T) item) (fiber compare constant)
      Iso.fun global (t , v) = t , Iso.fun ΣPathIsoPathΣ v
      Iso.inv global (t , v) = t , Iso.inv ΣPathIsoPathΣ v
      Iso.sec global _ = refl
      Iso.ret global _ = refl

  abstract
    sections : isEquiv compare → isEquiv S.sections
    sections h = lCancelIsEquiv ev S.sections composite at-point
      where
      composite : isEquiv (ev ∘ S.sections)
      equiv-proof composite z = isOfHLevelRetractFromIso 0 (invIso (At.join z)) (subst isContr
        (cong (Σ _) (funExt (At.same z)))
        (isOfHLevelRetractFromIso 0 (At.global z) (equiv-proof h (At.constant z))))

    twice : (n : ℕ) → isOfHLevel (suc n) T → isOfHLevel (suc n) (typ Y) →
      isEquiv compare → (s : (x : typ B) → D x) →
      isEquiv (cong {x = refl} {y = refl} (cong {x = s b} {y = s b} (read b)))
    twice n t u h s = S.twice n
      (λ _ → isOfHLevelΣ (suc n) t (λ _ → isOfHLevelPath (suc n) u _ _))
      (λ _ → isOfHLevelΠ (suc n) (λ _ → isOfHLevelPath (suc n) u _ _)) (sections h) s b
