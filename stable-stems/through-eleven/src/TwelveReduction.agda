{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelveReduction where

private
  module TwelveAdem where
    open import Cubical.Foundations.Prelude

    private
      module ConeGap where
        -- The intermediate cohomology groups needed for Sq⁴ Sq⁸ vanish.
        open import Cubical.Foundations.HLevels
        open import Cubical.Data.Nat using (ℕ)
        open import Cubical.Data.Unit using (tt)
        open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
        import Cubical.HITs.Pushout as P
        import Cubical.HITs.SetTruncation as ST
        import Cubical.HITs.PropositionalTruncation as T
        import Cubical.HITs.Truncation as Tr
        open import Cubical.Homotopy.Connected
        open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
        open import Cubical.Homotopy.EilenbergMacLane.Base
        open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
        open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
        import SyntheticGeometry.Cellular.HomotopyDimension as Dim

        module On (f : S₊ 23 → S₊ 12) where
          C = P.cofib f

          private
            abstract
              null : (n : ℕ) → isConnected 14 (EM ℤ/2 n) → isOfHLevel 25 (EM ℤ/2 n) →
                (u : coHom n ℤ/2 C) → u ≡ 0ₕ n
              null n c l = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
                T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (funExt (go v p)))
                  (Dim.sphere 12 (λ x → v (P.inr x) ≡ 0ₖ n)
                    (λ x → isConnectedPath 13 c _ _))
                where
                go : (v : C → EM ℤ/2 n) → ((x : S₊ 12) → v (P.inr x) ≡ 0ₖ n) →
                  (y : C) → v y ≡ 0ₖ n
                go v p = h
                  where
                  w : S₊ 23 → v (P.inl tt) ≡ 0ₖ n
                  w x = cong v (P.push x) ∙ p (f x)
                  r : (x : S₊ 23) → w (ptSn 23) ≡ w x
                  r x = cong (Tr.rec (isOfHLevelPath' 24 l _ _) w)
                    (isContr→isProp (sphereConnected 23) Tr.∣ ptSn 23 ∣ₕ Tr.∣ x ∣ₕ)
                  h : (y : C) → v y ≡ 0ₖ n
                  h (P.inl _) = w (ptSn 23)
                  h (P.inr x) = p x
                  h (P.push x i) = (_◁_ {A = λ j → v (P.push x j) ≡ 0ₖ n} (r x)
                    (λ j → compPath-filler' (cong v (P.push x)) (p (f x)) (~ j))) i

          abstract
            gap13 : (u : coHom 13 ℤ/2 C) → u ≡ 0ₕ 13
            gap13 = null 13 (isConnectedSubtr 14 0 (isConnectedEM {G' = ℤ/2} 13))
              (isOfHLevelPlus 10 (hLevelEM ℤ/2 13))
            gap14 : (u : coHom 14 ℤ/2 C) → u ≡ 0ₕ 14
            gap14 = null 14 (isConnectedSubtr 14 1 (isConnectedEM {G' = ℤ/2} 14))
              (isOfHLevelPlus 9 (hLevelEM ℤ/2 14))
            gap20 : (u : coHom 20 ℤ/2 C) → u ≡ 0ₕ 20
            gap20 = null 20 (isConnectedSubtr 14 7 (isConnectedEM {G' = ℤ/2} 20))
              (isOfHLevelPlus 3 (hLevelEM ℤ/2 20))

    -- Sq⁴ Sq⁸ = Sq¹² + Sq¹¹ Sq¹ + Sq¹⁰ Sq².
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Data.Nat.Order using (≤-refl)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
    open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
    open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
    open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
    import HopfInvariantOne.SteenrodSource.TotalSquares as Total
    import HopfInvariantOne.SteenrodSource.TotalAdem as Laws
    import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
    import HopfInvariantOne.Algebra.AdemWordCancellation as Adem

    module On (f : S₊ 23 → S₊ 12) where
      open ConeGap.On f
      module T = Total.Construction C
      module A = AbGroupStr (snd T.total)
      module Read (u : coHom 12 ℤ/2 C) where
        module R = Adem.At.With T.total (Laws.Construction.action C)
          (Exp.At.double-zero C) (T.ι 12 u)
        abstract
          vanishes : _⌣_ {G'' = ℤ/2Ring} u u ≡ 0ₕ 24
          vanishes = T.ι-injective 24
            (sym (T.Sq-below 12 12 ≤-refl u ∙ cong (T.ι 24) (SqH-top 12 ≤-refl u))
              ∙ sym (A.+IdR _) ∙ cong (R.value (12 ∷ []) A.+_) (sym rest)
              ∙ R.cancels 2 ((12 ∷ []) ∷ (4 ∷ 8 ∷ []) ∷ (11 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) refl
              ∙ sym (T.ι-zero 24))
            where
            four-eight : R.value (4 ∷ 8 ∷ []) ≡ A.0g
            four-eight = cong (fst (T.Sq 4))
              (T.Sq-lifts-zero 12 8 (4 , refl) u (gap20 _))
              ∙ IsGroupHom.pres1 (snd (T.Sq 4))
            eleven-one : R.value (11 ∷ 1 ∷ []) ≡ A.0g
            eleven-one = cong (fst (T.Sq 11))
              (T.Sq-lifts-zero 12 1 (11 , refl) u (gap13 _))
              ∙ IsGroupHom.pres1 (snd (T.Sq 11))
            ten-two : R.value (10 ∷ 2 ∷ []) ≡ A.0g
            ten-two = cong (fst (T.Sq 10))
              (T.Sq-lifts-zero 12 2 (10 , refl) u (gap14 _))
              ∙ IsGroupHom.pres1 (snd (T.Sq 10))
            rest : R.read ((4 ∷ 8 ∷ []) ∷ (11 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) ≡ A.0g
            rest = cong₂ A._+_ four-eight
              (cong₂ A._+_ eleven-one (A.+IdR _ ∙ ten-two) ∙ A.+IdL _) ∙ A.+IdL _

open import Cubical.Foundations.Prelude

private
  module Top where
    -- The top integral generator detects every coefficient operation
    -- of degree twenty-four on the cone. The codomain need only be sufficiently
    -- connected. It is not necessary to choose an orientation on its sphere.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int using (pos)
    open import Cubical.Data.Nat using (isSetℕ)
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

    module For (f : S₊∙ 23 →∙ S₊∙ 12) where
      C = P.cofib (fst f)
      α = Hopfα 10 f
      β = Hopfβ 10 f
      private
        module A = Q.Cell 12 (S₊ 12) (S₊ 23) (fst f) (Dim.sphere 12)
        swap : S₊ 24 → S₊ 24
        swap north = south
        swap south = north
        swap (merid a i) = merid a (~ i)
        involutive : (x : S₊ 24) → swap (swap x) ≡ x
        involutive north = refl
        involutive south = refl
        involutive (merid a i) = refl
        v : C → coHomK 24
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
          ; (P.inr _) → λ j → Tr.∣ merid (ptSn 23) (~ j) ∣ₕ
          ; (P.push a i) → λ j → Tr.∣ compPath-filler (merid a) (sym (merid (ptSn 23))) j i ∣ₕ })

        square : HopfInvariant 10 f ≡ pos 1 → α ⌣ α ≡ β
        square p = isoFunInjective (fst (Hopfβ-Iso 10 f)) _ _
          (sym (cong (Iso.fun (fst (Hopfβ-Iso 10 f)))
            (cong (λ k → subst (λ n → coHom n C) k (α ⌣ α))
              (isSetℕ 24 24 _ refl) ∙ transportRefl (α ⌣ α))) ∙ p ∙ sym (Hopfβ↦1 10 f))

        reflect : (Y : Type₀) → isConnected 15 Y → (h : coHomK 24 → Y) (o : Y) →
          ST.map (h ∘_) β ≡ ST.∣ (λ _ → o) ∣₂ →
          T.∥ ((x : S₊ 24) → h Tr.∣ x ∣ₕ ≡ o) ∥₁
        reflect Y c h o p = T.rec T.squash₁ (λ r →
          T.map (λ e x → cong (λ z → h Tr.∣ z ∣ₕ) (sym (involutive x)) ∙ e (swap x))
            (A.In.detect Y c (λ z → h Tr.∣ swap z ∣ₕ) (λ _ → o) (λ z → cong h (eq z) ∙ funExt⁻ r (rev z))))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = h ∘ v} {b = λ _ → o})
            (cong (ST.map (h ∘_)) orientation ∙ p))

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
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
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

open import TwelveParity using (NoOne)

Low = coHomK 12 → EM ℤ/2 12
High = coHomK 24 → EM ℤ/2 24

Essential : High → Type₀
Essential h = ¬ ((s : S₊ 24) → h Tr.∣ s ∣ₕ ≡ F.0ₖ 24)

Compatible : Low → High → Type₀
Compatible l h = (x y : coHomK 12) → h (x ⌣ₖ y) ≡ Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = 12} {m = 12} (l x) (l y)

module On (l : Low) (h : High) (e : Essential h) (p : Compatible l h) where
  private
    abstract
      zero : (f : S₊∙ 23 →∙ S₊∙ 12) (a : coHom 12 (Top.For.C f)) →
        ST.map (h ∘_) (a ⌣ a) ≡ ST.∣ (λ _ → F.0ₖ 24) ∣₂
      zero f = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (funExt λ x → p (u x) (u x)) ∙ TwelveAdem.On.Read.vanishes (fst f) ST.∣ l ∘ u ∣₂

      no : (f : S₊∙ 23 →∙ S₊∙ 12) → ¬ HopfInvariant 10 f ≡ pos 1
      no f r = T.rec isProp⊥ e (Top.For.reflect f (EM ℤ/2 24)
        (isConnectedSubtr 15 10 (isConnectedEM {G' = ℤ/2} 24)) h (F.0ₖ 24)
        (sym (cong (ST.map (h ∘_)) (Top.For.square f r)) ∙ zero f (Top.For.α f)))

  abstract
    result : NoOne
    result = ST.elim (λ _ → isProp→isSet (isProp¬ _)) no
