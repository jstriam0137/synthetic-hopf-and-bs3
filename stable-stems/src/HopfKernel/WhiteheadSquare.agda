-- The Hopf invariant of a Whitehead square in even dimension.
-- Adapted from Cubical.Homotopy.HopfInvariant.Brunerie and
-- Cubical.ZCohomology.Groups.SphereProduct (see licenses/Cubical-LICENSE).
-- The cofiber comparison follows HopfKernel.Brunerie.
{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfKernel.WhiteheadSquare where

open import Cubical.Homotopy.HopfInvariant.Base
open import Cubical.Homotopy.Group.Pi4S3.S3PushoutIso using (Pushout⋁↪fold⋁)
open import Cubical.Homotopy.Whitehead

open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.MayerVietorisUnreduced
open import Cubical.ZCohomology.Groups.Sn
open import Cubical.ZCohomology.Groups.Wedge
open import Cubical.ZCohomology.Groups.SphereProduct
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv

open import Cubical.Data.Sigma
open import Cubical.Data.Int using (_+_ ; abs ; ⊎→abs)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat renaming (_+_ to _+ℕ_)
open import Cubical.Data.Unit
open import Cubical.Data.Sum renaming (rec to ⊎rec)

open import Cubical.HITs.Pushout
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Join
open import Cubical.HITs.Susp using (north ; south ; merid)
open import Cubical.HITs.Wedge
open import Cubical.HITs.Truncation
open import Cubical.HITs.SetTruncation
  renaming (elim to sElim)
import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen)
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
import HopfKernel.JamesStage as James

open Iso
open IsGroupHom
open PlusBis

-- The two generators on a product of positive-dimensional spheres.
left : (n m : ℕ) → coHom (suc n) (S₊ (suc n) × S₊ (suc m))
left n m = ∣ (λ x → ∣ fst x ∣) ∣₂

right : (n m : ℕ) → coHom (suc m) (S₊ (suc n) × S₊ (suc m))
right n m = ∣ (λ x → ∣ snd x ∣) ∣₂

-- The suspension isomorphism sends the cross product to the next
-- cross product. On a meridian this is the defining loop of cup.
suspend-cross : (n m : ℕ)
  → fun (fst (×leftSuspensionIso n m)) (left n m ⌣ right n m)
    ≡ left (suc n) m ⌣ right (suc n) m
suspend-cross n m =
  cong ∣_∣₂ (funExt (uncurry λ { north y → refl
                                ; south y → refl
                                ; (merid a i) y → refl }))

-- Normalize the orientation with the coordinate already provided by
-- Cubical. The circle starts the induction on the left dimension.
cross-unit : (n m : ℕ)
  → fun (fst (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ n m)) (left n m ⌣ right n m) ≡ 1
cross-unit zero m =
  cong (fun (fst (Hⁿ-Sⁿ≅ℤ m)))
    (cong (inv (fst circle)) (sym base-cross) ∙ ret (fst circle) ∣ ∣_∣ₕ ∣₂)
  ∙ HⁿSⁿ-gen m
  where
  circle = Hⁿ-Sⁿ≅Hⁿ-S¹×Sⁿ m
  base-cross : fun (fst circle) ∣ ∣_∣ₕ ∣₂ ≡ left 0 m ⌣ right 0 m
  base-cross = cong ∣_∣₂ (funExt (uncurry λ { base y → refl ; (loop i) y → refl }))
cross-unit (suc n) m =
  cong (fun (fst (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ n m)))
    (cong (inv step) (sym (suspend-cross n m)) ∙ ret step (left n m ⌣ right n m))
  ∙ cross-unit n m
  where
  step = fst (×leftSuspensionIso n m)


-- A choice of generator can change the sign but not the magnitude.
-- Apply this once in the top cohomology of the attaching space.
twice-up-to-sign : {G : Group₀} (u v : GroupEquiv G ℤGroup)
  (z : fst G) → fst (fst u) z ≡ 2
  → (fst (fst v) z ≡ 2) ⊎ (fst (fst v) z ≡ -2)
twice-up-to-sign {G} u v z degree =
  ⊎rec (λ p → inl (twice ∙ cong (λ j → j + j) p))
       (λ p → inr (twice ∙ cong (λ j → j + j) p))
       (groupEquivPresGen G u g (inl unit) v)
  where
  module G = GroupStr (snd G)
  g = invEq (fst u) 1
  unit = secEq (fst u) 1
  double : z ≡ g G.· g
  double = sym (retEq (fst u) z)
    ∙ cong (invEq (fst u))
        (degree ∙ sym (pres· (snd u) g g ∙ cong (λ j → j + j) unit))
    ∙ retEq (fst u) (g G.· g)
  twice : fst (fst v) z ≡ fst (fst v) g + fst (fst v) g
  twice = cong (fst (fst v)) double ∙ pres· (snd v) g g

-- Cup products and Hopfβ use two presentations of the top degree.
-- Reconcile them once, without reducing a transport on a cochain.
private
  compare-degrees : {A : Type} {j k : ℕ} (p : j ≡ k)
    (u : GroupEquiv (coHomGr j A) ℤGroup) (z : coHom j A)
    → fst (fst u) z ≡ 2 → (v : GroupEquiv (coHomGr k A) ℤGroup)
    → let t = fst (fst v) (subst (λ l → coHom l A) p z)
      in (t ≡ 2) ⊎ (t ≡ -2)
  compare-degrees {A} {j} p u z degree =
    J (λ k q → (v : GroupEquiv (coHomGr k A) ℤGroup)
       → let t = fst (fst v) (subst (λ l → coHom l A) q z)
         in (t ≡ 2) ⊎ (t ≡ -2))
      (λ v → twice-up-to-sign u v (subst (λ l → coHom l A) refl z)
        (cong (fst (fst u)) (transportRefl z) ∙ degree)) p

  above : (n m : ℕ) → suc (n +ℕ m) ≡ m → ⊥.⊥
  above n zero = snotz
  above n (suc m) p = above n m (sym (+-suc n m) ∙ cong predℕ p)

  even-factor : {k : ℕ} (n : ℕ) → isEvenT n
    → (p : isEvenT n ⊎ isOddT n) (u : coHomK k) → -ₖ'-gen n n p p u ≡ u
  even-factor n even (inl p) u = -ₖ'-gen-inl-left n n p (inl p) u
  even-factor n even (inr q) u = ⊥.rec (¬evenAndOdd n (even , q))


-- The restriction to the product is an isomorphism in top degree.
-- Both adjacent wedge groups vanish, as does the sphere summand.
module Fold (r : ℕ) where
  private
    m = suc r
    d = suc m
    t = m +ℕ m
    top = d +' d
    sphere = S₊∙ d
    P = Pushout⋁↪fold⋁ sphere
    module V = MV _ _ (sphere ⋁ sphere) ⋁↪ fold⋁

    sphere-vanishes : (n : ℕ) → (n ≡ m → ⊥.⊥) → isContr (coHom (suc n) (S₊ d))
    sphere-vanishes n p = isOfHLevelRetractFromIso 0 (fst (Hⁿ-Sᵐ≅0 n m p)) isContrUnit

    wedge-vanishes : (n : ℕ) → (n ≡ m → ⊥.⊥) → isContr (coHom (suc n) (sphere ⋁ sphere))
    wedge-vanishes n p = isOfHLevelRetractFromIso 0 (fst (Hⁿ-⋁ sphere sphere n))
      (isContrΣ (sphere-vanishes n p) (λ _ → sphere-vanishes n p))

    both : isEquiv (fst (V.i top))
    both = SES→isEquiv
      (isContr→≡UnitGroup (wedge-vanishes t (above r m)))
      (isContr→≡UnitGroup (wedge-vanishes (suc t) (above m m)))
      (V.d (suc t)) (V.i top) (V.Δ top) (V.Ker-i⊂Im-d (suc t)) (V.Ker-Δ⊂Im-i top)

  restrict : GroupEquiv (coHomGr top P) (coHomGr top (S₊ d × S₊ d))
  fst (fst restrict) = coHomFun top inl
  snd (fst restrict) = subst isEquiv
    (funExt (sElim (λ _ → isSetPathImplicit) (λ _ → refl)))
    (snd (compEquiv (fst (V.i top) , both)
      (Σ-contractSnd (λ _ → sphere-vanishes (suc t) (above m m)))))
  snd restrict = snd (coHomMorph top inl)

  -- A degree-d class on the fold restricts along both axes to the
  -- same class on the sphere. The wedge connectivity theorem then
  -- identifies its restriction to the product.
  restrict-sum : (z : coHom d P) → coHomFun d inr z ≡ ∣ ∣_∣ ∣₂
    → coHomFun d inl z ≡ left m m +ₕ right m m
  restrict-sum = sElim (λ _ → isSetΠ λ _ → isSetPathImplicit)
    λ f p → PT.rec
      (squash₂ _ _)
      (λ h → cong ∣_∣₂ (funExt (uncurry
        (wedgeconFun m m (λ _ _ → level _ _)
          (λ x → cong f (push (inr x)) ∙∙ funExt⁻ h x ∙∙ refl)
          (λ x → cong f (push (inl x)) ∙∙ funExt⁻ h x ∙∙ sym (rUnitₖ d ∣ x ∣ₕ))
          (cong (_∙∙ funExt⁻ h north ∙∙ refl)
            (cong (cong f) λ j i → push (push tt j) i))))))
      (fun PathIdTrunc₀Iso p)
    where
    level : (u v : coHomK d) → isOfHLevel (d +ℕ d) (u ≡ v)
    level u v = subst (λ k → isOfHLevel k (u ≡ v)) (sym (+-suc d m))
      (isOfHLevelPlus' {n = m} (suc d) (isOfHLevelPath' (suc d) (isOfHLevelTrunc (suc (suc d))) u v))


  -- Each square is pulled back from a sphere, where the top group
  -- vanishes. Only the two mixed products survive.
  private
    x = left m m
    y = right m m

    zero-square : (p : S₊ d × S₊ d → S₊ d)
      → let z = coHomFun d p ∣ ∣_∣ₕ ∣₂ in z ⌣ z ≡ 0ₕ top
    zero-square p = cong (coHomFun top p)
      (isContr→isProp (sphere-vanishes (suc t) (above m m))
        (_⌣_ {n = d} {m = d} ∣ ∣_∣ₕ ∣₂ ∣ ∣_∣ₕ ∣₂) (0ₕ top))

    even-sign : isEvenT d → (u : coHom top (S₊ d × S₊ d)) → (-ₕ'^ d · d) u ≡ u
    even-sign even = sElim (λ _ → isSetPathImplicit) λ f →
      cong ∣_∣₂ (funExt λ a → even-factor d even (evenOrOdd d) (f a))

    commute : isEvenT d → y ⌣ x ≡ x ⌣ y
    commute even = gradedComm'-⌣ d d y x ∙ even-sign even _
      ∙ cong (λ p → subst (λ k → coHom k (S₊ d × S₊ d)) p (x ⌣ y))
             (isSetℕ top top (+'-comm d d) refl)
      ∙ transportRefl (x ⌣ y)

  square : isEvenT d → (x +ₕ y) ⌣ (x +ₕ y) ≡ x ⌣ y +ₕ x ⌣ y
  square even =
    leftDistr-⌣ d d (x +ₕ y) x y
    ∙ cong₂ _+ₕ_ (rightDistr-⌣ d d x y x) (rightDistr-⌣ d d x y y)
    ∙ cong₂ _+ₕ_ (cong (_+ₕ y ⌣ x) (zero-square fst) ∙ lUnitₕ top (y ⌣ x) ∙ commute even)
                 (cong (x ⌣ y +ₕ_) (zero-square snd) ∙ rUnitₕ top (x ⌣ y))

  product-degree : isEvenT d → (z : coHom d P) → coHomFun d inr z ≡ ∣ ∣_∣ ∣₂
    → fun (fst (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ m m)) (coHomFun top inl (z ⌣ z)) ≡ 2
  product-degree even z hz =
    cong (fun (fst scale))
      (natural z ∙ cong (λ u → u ⌣ u) (restrict-sum z hz) ∙ square even)
    ∙ pres· (snd scale) (x ⌣ y) (x ⌣ y)
    ∙ cong (λ k → k + k) (cross-unit m m)
    where
    scale = Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ m m
    natural : (a : coHom d P)
      → coHomFun top inl (a ⌣ a) ≡ coHomFun d inl a ⌣ coHomFun d inl a
    natural = sElim (λ _ → isSetPathImplicit) λ _ → refl


-- A pointed identification with the join lets us state the result
-- independently of the arithmetic convention for the source sphere.
module Whitehead (r : ℕ)
  (chart : Iso (S₊ (3 +ℕ r +ℕ r)) (join (S₊ (suc r)) (S₊ (suc r))))
  (point : fun chart (ptSn (3 +ℕ r +ℕ r)) ≡ inl (ptSn (suc r))) where

  private
    m = suc r
    d = suc m
    top = d +' d
    module Cell = James.Cell (S₊∙ m)
    pre = [_∣_]-pre {n = m} {m = m} (idfun∙ (S₊∙ d)) (idfun∙ (S₊∙ d))

  attaching : S₊∙ (3 +ℕ r +ℕ r) →∙ S₊∙ d
  attaching = pre ∘∙ (fun chart , point)

  private
    C = HopfInvariantPush r (fst attaching)
    P = Pushout⋁↪fold⋁ (S₊∙ d)

    fold-to-pre : (x : join (S₊ m) (S₊ m)) → fold⋁ (Cell.W x) ≡ fst pre x
    fold-to-pre (inl x) = refl
    fold-to-pre (inr x) = refl
    fold-to-pre (push a b i) j = helper j i
      where
      helper : cong (fold⋁ ∘ Cell.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
      helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
        ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

    -- Identify the Whitehead cofiber with the fold pushout through
    -- the second James stage, keeping the bottom sphere fixed.
    cofiber : Iso C P
    cofiber = compIso (equivToIso attach) (compIso
      (invIso (equivToIso Cell.M≃C)) (equivToIso Cell.M≃J₂push))
      where
      attach : C ≃ Cell.C
      attach = pushoutEquiv _ _ _ _ (isoToEquiv chart) (idEquiv Unit) (idEquiv (S₊ d))
        refl (funExt (λ s → sym (fold-to-pre (fun chart s))))

    α = Hopfα r attaching
    on-fold = coHomFun d (inv cofiber) α
    bottom : coHomFun d inr on-fold ≡ ∣ ∣_∣ ∣₂
    bottom = refl

    scale : GroupEquiv (coHomGr top C) ℤGroup
    scale = compGroupEquiv (GroupIso→GroupEquiv (invGroupIso (coHomIso top cofiber)))
      (compGroupEquiv (Fold.restrict r) (GroupIso→GroupEquiv (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ m m)))

  module Even (even : isEvenT d) where
    abstract
      whitehead-invariant-signed : (HopfInvariant r attaching ≡ 2) ⊎ (HopfInvariant r attaching ≡ -2)
      whitehead-invariant-signed = compare-degrees (λ i → suc (suc (suc (+-suc r r i))))
        scale (α ⌣ α) (Fold.product-degree r even on-fold bottom)
        (GroupIso→GroupEquiv (Hopfβ-Iso r attaching))

      whitehead-invariant : abs (HopfInvariant r attaching) ≡ 2
      whitehead-invariant = ⊎→abs _ 2 whitehead-invariant-signed

-- In a variable dimension the Whitehead product and HopfInvariant
-- write the dimension of the source as 1 + ((1+r) + (1+r)) and
-- 3 + (r+r), respectively. Reindex the pointed join chart itself.
module Standard (r : ℕ) where
  private
    m = suc r
    Chart : ℕ → Type
    Chart n = Σ[ i ∈ Iso (S₊ n) (join (S₊ m) (S₊ m)) ] fun i (ptSn n) ≡ inl (ptSn m)

    chart : Chart (3 +ℕ r +ℕ r)
    chart = subst Chart (cong (suc ∘ suc) (+-suc r r)) (invIso (IsoSphereJoin m m) , refl)

  open Whitehead r (fst chart) (snd chart) public

-- In fixed dimensions all source degrees agree by reduction. Use the
-- original sphere-to-join maps so the existing attaching maps compute.
module Four  = Whitehead.Even 2 (invIso (IsoSphereJoin 3 3)) refl tt
module Six   = Whitehead.Even 4 (invIso (IsoSphereJoin 5 5)) refl tt
module Eight = Whitehead.Even 6 (invIso (IsoSphereJoin 7 7)) refl tt

