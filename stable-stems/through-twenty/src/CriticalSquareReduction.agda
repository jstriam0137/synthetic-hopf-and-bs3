{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CriticalSquareReduction where

open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')

-- Compare the integral Hopf invariant with the mod-2 cup square.
-- Double negation suffices, since the goal is a nonexistence result.
open import Cubical.Foundations.Prelude
module At (d : ℕ) where
  private
    q = 2 + d
    u = 3 + (d + d)
    M = suc u
    r = q +' q
    degree : r ≡ M
    degree i = suc (suc (suc (+-suc d d i)))
  private
    module Top where
      -- The top integral generator detects every coefficient operation
      -- of degree twice the bottom degree on the cone. The codomain need only be sufficiently
      -- connected. It is not necessary to choose an orientation on its sphere.
      open import Cubical.Foundations.Pointed
      open import Cubical.Foundations.Function using (_∘_)
      open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.Data.Int using (pos)
      open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
      open import Cubical.HITs.Susp using (north; south; merid)
      import Cubical.HITs.Pushout as P
      import Cubical.HITs.SetTruncation as ST
      import Cubical.HITs.PropositionalTruncation as T
      import Cubical.HITs.Truncation as Tr
      open import Cubical.Homotopy.Connected
      open import Cubical.Homotopy.HopfInvariant.Base
      open import Cubical.ZCohomology.Base
      open import Cubical.ZCohomology.RingStructure.CupProduct
      import SyntheticGeometry.Cellular.HomotopyDimension as Dim
      import StemSeven.TopQuotient as Q
      open import StemSeven.CellCollapse using (collapse)

      module For (f : S₊∙ u →∙ S₊∙ q) where
        C = P.cofib (fst f)
        α = Hopfα d f
        β = Hopfβ d f
        private
          module A = Q.Cell q (S₊ q) (S₊ u) (fst f) (Dim.sphere q)
          swap : S₊ M → S₊ M
          swap north = south
          swap south = north
          swap (merid a i) = merid a (~ i)
          involutive : (x : S₊ M) → swap (swap x) ≡ x
          involutive north = refl
          involutive south = refl
          involutive (merid a i) = refl
          v : C → coHomK M
          v z = Tr.∣ collapse z ∣ₕ
          rev : A.C → C
          rev (P.inl a) = P.inr a
          rev (P.inr _) = P.inl tt
          rev (P.push a i) = P.push a (~ i)
          eq : (u : A.C) → Tr.∣ swap (A.Q u) ∣ₕ ≡ v (rev u)
          eq (P.inl a) = refl
          eq (P.inr _) = refl
          eq (P.push a i) = refl

        abstract
          orientation : ST.∣ v ∣₂ ≡ β
          orientation = cong ST.∣_∣₂ (funExt λ
            { (P.inl _) → refl
            ; (P.inr _) → λ j → Tr.∣ merid (ptSn u) (~ j) ∣ₕ
            ; (P.push a i) → λ j → Tr.∣ compPath-filler (merid a) (sym (merid (ptSn u))) j i ∣ₕ })

          square : HopfInvariant d f ≡ pos 1 →
            subst (λ n → coHom n C) degree (α ⌣ α) ≡ β
          square p = isoFunInjective (fst (Hopfβ-Iso d f)) _ _ (p ∙ sym (Hopfβ↦1 d f))

          reflect : (Y : Type₀) → isConnected (5 + d) Y → (h : coHomK M → Y) (o : Y) →
            ST.map (h ∘_) β ≡ ST.∣ (λ _ → o) ∣₂ →
            T.∥ ((x : S₊ M) → h Tr.∣ x ∣ₕ ≡ o) ∥₁
          reflect Y c h o p = T.rec T.squash₁ (λ r →
            T.map (λ e x → cong (λ z → h Tr.∣ z ∣ₕ) (sym (involutive x)) ∙ e (swap x))
              (A.In.detect Y c (λ z → h Tr.∣ swap z ∣ₕ) (λ _ → o) (λ z → cong h (eq z) ∙ funExt⁻ r (rev z))))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = h ∘ v} {b = λ _ → o})
              (cong (ST.map (h ∘_)) orientation ∙ p))

          detect : (Y : Type₀) → isConnected (5 + d) Y → (o : Y) →
            (s : ℕ) (p : u ≡ s) (x : coHom (suc s) C) (h : coHomK (suc s) → Y) →
            subst (λ n → coHom n C) (cong suc (sym p)) x ≡ β →
            ST.map (h ∘_) x ≡ ST.∣ (λ _ → o) ∣₂ →
            T.∥ ((a : S₊ (suc s)) → h Tr.∣ a ∣ₕ ≡ o) ∥₁
          detect Y c o s p = J {x = u} (λ s p → (x : coHom (suc s) C) (h : coHomK (suc s) → Y) →
            subst (λ n → coHom n C) (cong suc (sym p)) x ≡ β →
            ST.map (h ∘_) x ≡ ST.∣ (λ _ → o) ∣₂ →
            T.∥ ((a : S₊ (suc s)) → h Tr.∣ a ∣ₕ ≡ o) ∥₁)
            (λ x h t z → reflect Y c h o (cong (ST.map (h ∘_)) (sym t ∙ transportRefl x) ∙ z)) p

  -- A single change-of-coefficients identity now suffices. No
  -- naturality assumption on a Steenrod operation occurs here.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Int using (pos)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.Relation.Nullary using (¬_; isProp¬)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedSubtr')
  open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant)
  open import Cubical.ZCohomology.Base
  open import Cubical.ZCohomology.RingStructure.CupProduct
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  import Cubical.Homotopy.EilenbergMacLane.Base as F
  import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
  import Cubical.Cohomology.EilenbergMacLane.CupProduct as CupH

  NoOne : Type₀
  NoOne = (a : π' u (S₊∙ q)) → ¬ fst (GroupHom-HopfInvariant-π' d) a ≡ pos 1

  Low = coHomK q → EM ℤ/2 q
  High = coHomK r → EM ℤ/2 r

  Essential : High → Type₀
  Essential h = ¬ ((s : S₊ r) → h Tr.∣ s ∣ₕ ≡ F.0ₖ r)

  Compatible : Low → High → Type₀
  Compatible l h = (x y : coHomK q) → h (x ⌣ₖ y) ≡ Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = q} {m = q} (l x) (l y)

  import Cubical.HITs.Pushout as P
  import Cubical.Cohomology.EilenbergMacLane.Base as Mod

  NoSquare : Type₀
  NoSquare = (f : S₊ u → S₊ q) (u : Mod.coHom q ℤ/2 (P.cofib f)) →
    ¬ ¬ (CupH._⌣_ {G'' = ℤ/2Ring} u u ≡ Mod.0ₕ r)

  module On (l : Low) (h : High) (e : Essential h) (p : Compatible l h) where
    private
      abstract
        no : NoSquare → (f : S₊∙ u →∙ S₊∙ q) → ¬ HopfInvariant d f ≡ pos 1
        no none f t = ST.elim
          {B = λ a → subst (λ n → coHom n (Top.For.C f)) degree (a ⌣ a) ≡ Top.For.β f → ⊥}
          (λ _ → isProp→isSet (isPropΠ (λ _ → isProp⊥)))
          (λ v eq → none (fst f) ST.∣ l ∘ v ∣₂ λ z → T.rec isProp⊥ e (Top.For.detect f (EM ℤ/2 r)
            (isConnectedSubtr' d (5 + d) (subst (λ j → Cubical.Homotopy.Connected.isConnected (suc j) (EM ℤ/2 r))
              degree (isConnectedEM {G' = ℤ/2} r))) (F.0ₖ r)
            (2 + (d + suc d)) (λ i → suc (suc (+-suc d d (~ i)))) ST.∣ (λ x → v x ⌣ₖ v x) ∣₂ h eq
            (cong ST.∣_∣₂ (funExt λ x → p (v x) (v x)) ∙ z)))
          (Top.For.α f) (Top.For.square f t)

    abstract
      result : NoSquare → NoOne
      result none = ST.elim (λ _ → isProp→isSet (isProp¬ _)) (no none)

  -- Positive integral cup products have already been compared with
  -- their reductions in arbitrary bidegrees. Specialize that result
  -- to the two equal factors on the attaching cone.
  open import TenImageCone using (module Reduction)
  open import StemSeven.CupIteration using (red; nonzero)

  abstract
    excludes : NoSquare → NoOne
    excludes = On.result (red m) (red top) (nonzero top) (Reduction.Product.compare m m)
      where
      m top : ℕ
      m = suc d
      top = suc (m + m)
