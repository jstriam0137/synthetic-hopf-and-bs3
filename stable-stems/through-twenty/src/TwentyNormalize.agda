{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyNormalize where

-- Among maps D → X₃ whose evaluations on γ have fourth multiple κν²,
-- retain the sign for which twice the evaluation is the chosen half.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module CyclicHalfOrientation where
  -- Among halves of a nonzero involution, negation exchanges the two
  -- possibilities. Only the image of the 2-primary subgroup is needed.
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Data.Sum.Base using (_⊎_)
  import Cubical.Data.Sum as Sum
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv; GroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import StemSeven.TorsionTransfer using (Comm)
  open import BinaryDescent using (doubles)
  open import ThreeByThree using (Period)
  open import DyadicPowers using (dyadic)
  import ProjectedHalfLabel
  open IsGroupHom

  module At {G H : Group₀} (c : Comm G) (p : GroupHom G H) (i : GroupHom H G)
    (read : (x : fst G) → dyadic G 1 x ≡ GroupStr.1g (snd G) → fst i (fst p x) ≡ x)
    (n m : ℕ) (size : 2 · m ≡ suc n)
    (e : T.∥ GroupEquiv (ℤGroup/ suc n) H ∥₁)
    (w : fst G) (period : dyadic G 1 w ≡ GroupStr.1g (snd G))
    (live : ¬ (w ≡ GroupStr.1g (snd G)))
    (h : fst G) (mark : dyadic G 1 h ≡ w) where
    private
      module A = GroupStr (snd G)
      module B = GroupTheory G using (invUniqueR)

      abstract
        mono : (v : fst G) → Period 2 G v → isInKer p v → v ≡ A.1g
        mono v r k = sym (read v (doubles G 1 v ∙ r)) ∙ cong (fst i) k ∙ pres1 (snd i)

      module Roots = ProjectedHalfLabel.At c p mono n m size e w
        (sym (doubles G 1 w) ∙ period) live using (shift)

      abstract
        reverse : (z : fst G) → dyadic G 1 z ≡ w → A.inv z ≡ z A.· w
        reverse z t = sym (B.invUniqueR {g = z} {h = z A.· w}
          (A.·Assoc z z w ∙ cong (A._· w) t ∙ period))

    abstract
      orient : (z : fst G) → dyadic G 1 z ≡ w → (z ≡ h) ⊎ (A.inv z ≡ h)
      orient z t = Sum.map (λ q → q) (λ q → reverse z t ∙ q)
        (Roots.shift z h (sym (doubles G 1 z) ∙ t) (sym (doubles G 1 h) ∙ mark))

private module ThreeCellHalf where
  -- Normalize the value of a map on an arbitrary spherical class of
  -- the complex using the two possible halves of the target involution.

  open import Cubical.Foundations.Pointed
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Base using (GroupStr)

  private module ThreeCellOrientation where
    -- Normalize a doubled evaluation by reflecting the three-cell source.
    -- The bottom has order at most two, and all mod-two readings persist.

    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

    private module ThreeCellSign where
      -- The three-cell complex admits a sign reversal. It reverses the
      -- entire group π₆₆, independently of any choice of coextension γ.

      open import Cubical.Homotopy.Connected
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

      private module FreudenthalReflection where
        -- A choice of sign on a finite-dimensional complex in the stable range.
        -- Lift loop reversal along X → ΩΣX. The lift reverses every stable
        -- spherical class and fixes all mod-two cohomology classes.
        open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
        open import Cubical.Foundations.Equiv using (fiber; invEq; retEq)
        open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
        open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; rCancel)
        open import Cubical.Data.Nat using (ℕ; suc; _+_)
        open import Cubical.Data.Nat.Order using (_≤_)
        open import Cubical.Data.Sigma using (ΣPathP)
        open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
        open import Cubical.HITs.Susp using (Susp; north; south; merid; toSusp)
        open import Cubical.Homotopy.Loopspace using (Ω)
        open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
        open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; -Π)
        open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
        open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
        open import Cubical.Homotopy.EilenbergMacLane.Properties using
          (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; isHomogeneousEM)
        open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
        open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
        import PointedSectionClass
        open import SuspendedClasses using (pointed; step)
        open IsGroupHom
        open ST using (∣_∣₂)

        module At (X : Pointed₀) where
          σ = toSusp X
          Sign : (X →∙ X) → Type₀
          Sign v = (x : typ X) → σ (fst v x) ≡ sym (σ x)

          module Range (m d : ℕ) (c : isConnected (3 + m) (typ X))
            (dim : Dimension ℓ-zero d (typ X)) (r : 2 + d ≤ (2 + m) + (2 + m)) where
            private
              conn : isConnectedFun (2 + d) σ
              conn = isConnectedFun≤ (2 + d) _ σ r (isConnectedσ (suc m) {A = X} c)

              P : typ X → Type₀
              P x = fiber σ (sym (σ x))

              module Sections = PointedSectionClass.At dim P
                (λ x → conn (sym (σ x))) (λ u → fst (u (pt X)) ≡ pt X)
                (λ u → isConnectedPath 2 (isConnectedSubtr' m 3 c) _ _) using (chosen)

            abstract
              chosen : ST.∥ Σ[ v ∈ (X →∙ X) ] Sign v ∥₂
              chosen = ST.map (λ { (u , p) → ((λ x → fst (u x)) , p) , (λ x → snd (u x)) })
                Sections.chosen

              exists : T.∥ Σ[ v ∈ (X →∙ X) ] Sign v ∥₁
              exists = ST.rec (isProp→isSet T.squash₁) T.∣_∣₁ chosen

              involutive : (v : X →∙ X) → Sign v → ∣ v ∘∙ v ∣₂ ≡ ∣ idfun∙ X ∣₂
              involutive v h = T.rec (ST.squash₂ _ _) (λ u →
                pointed (isConnectedSubtr' m 3 c) _ _ (funExt λ x → fst (u x)))
                (dim Q (λ x → isConnectedCong (suc d) σ conn (loop x)))
                where
                loop : (x : typ X) → σ (fst v (fst v x)) ≡ σ x
                loop x = h (fst v x) ∙ cong sym (h x)
                Q : typ X → Type₀
                Q x = fiber (cong σ) (loop x)

          module Effect (v : X →∙ X) (h : Sign v) where
            private
              module Loop {Y : Pointed₀} (a : X →∙ Ω Y) where
                adj : Susp (typ X) → typ Y
                adj north = pt Y
                adj south = pt Y
                adj (merid x i) = fst a x i

                abstract
                  read : (x : typ X) → cong adj (σ x) ≡ fst a x
                  read x = cong-∙ adj (merid x) (sym (merid (pt X)))
                    ∙ cong (fst a x ∙_) (cong sym (snd a)) ∙ sym (rUnit _)

                  reverse : (x : typ X) → fst a (fst v x) ≡ sym (fst a x)
                  reverse x = sym (read _) ∙ cong (cong adj) (h x) ∙ cong sym (read x)

              abstract
                inv-susp : (n : ℕ) (f : S₊∙ (suc n) →∙ X) →
                  suspMap n (v ∘∙ f) ≡ -Π (suspMap n f)
                inv-susp n f = ΣPathP (funExt path , refl)
                  where
                  swap : (x : S₊ (suc n)) → σ (fst v (fst f x))
                    ≡ sym (cong (fst (suspMap n f)) (merid x ∙ sym (merid (pt (S₊∙ (suc n))))))
                  swap x = h (fst f x) ∙ cong sym (rUnit (σ (fst f x))
                    ∙ cong (σ (fst f x) ∙_) (sym (cong sym (cong σ (snd f)
                      ∙ rCancel (merid (pt X)))))
                    ∙ sym (cong-∙ (fst (suspMap n f)) (merid x) (sym (merid (pt (S₊∙ (suc n)))))))
                  path : (x : S₊ (2 + n)) → fst (suspMap n (v ∘∙ f)) x ≡ fst (-Π (suspMap n f)) x
                  path north = refl
                  path south = refl
                  path (merid x i) j = swap x j i

            abstract
              fixed : (n : ℕ) (f : X →∙ EM∙ ℤ/2 n) → f ∘∙ v ≡ f
              fixed n f = →∙Homogeneous≡ (isHomogeneousEM n) (funExt λ x →
                isoFunInjective e _ _ (Loop.reverse a x ∙ sym (symConst-ℤ/2 (suc n) _ _)))
                where
                e : Iso (typ (EM∙ ℤ/2 n)) (typ (Ω (EM∙ ℤ/2 (suc n))))
                e = Iso-EM-ΩEM+1 {G = ℤ/2} n
                a : X →∙ Ω (EM∙ ℤ/2 (suc n))
                a = (λ x → Iso.fun e (fst f x)) , cong (Iso.fun e) (snd f) ∙ EM→ΩEM+1-0ₖ n

              negative : (m n : ℕ) → isConnected (2 + m) (typ X) → 2 + n ≤ m + suc m →
                (x : π' (suc n) X) → fst (π'∘∙Hom n v) x ≡ GroupStr.inv (snd (π'Gr n X)) x
              negative m n c r = let e = step X m n c r in ST.elim (λ _ → ST.isSetPathImplicit) λ f →
                sym (retEq (fst e) _) ∙ cong (invEq (fst e))
                  (cong ∣_∣₂ (inv-susp n f) ∙ sym (presinv (snd e) ∣ f ∣₂)) ∙ retEq (fst e) _

      open import Cubical.Data.Nat using (ℕ)
      open import Cubical.Data.Unit using (Unit; tt)
      open import Cubical.HITs.Sn using (sphereConnected)
      open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
      open import ThreeCellNormalized using (D; module M; module Stage) renaming (bottom to j)
      open import MarkedTripleRise using (twice)
      import SyntheticGeometry.Cellular.HomotopyDimension as Dim

      open IsGroupHom
      open ST using (∣_∣₂)

      private
        module A = FreudenthalReflection.At D using (module Effect; module Range; Sign)
        abstract
          connected : isConnected 61 (typ D)
          connected = isConnectedCofib 59 {f = fst Stage.c}
            (isConnectedFunCancel' (fst Stage.c) (λ _ → tt) 60
              (isConnected→isConnectedFun _ middle)
              (isConnected→isConnectedFun _ (isConnectedSubtr 60 3 (sphereConnected 62))))
            where
            middle : isConnected 61 (typ M.Cofiber)
            middle = isConnectedCofib 59 {f = fst (twice 59)}
              (isConnectedFunCancel' (fst (twice 59)) (λ _ → tt) 60
                (isConnected→isConnectedFun _ (sphereConnected 60))
                (isConnected→isConnectedFun _ (isConnectedSubtr 60 1 (sphereConnected 60))))

          small : (n : ℕ) → Dim.Dimension ℓ-zero n Unit
          small n P con = T.map (λ x → λ { tt → x }) (Dim.inhabited (isConnectedSubtr' n 1 (con tt)))

          dimension : Dim.Dimension ℓ-zero 63 (typ D)
          dimension = Dim.pushout 62 (λ _ → tt) (fst Stage.c) (Dim.sphere 62) (small 63)
            (Dim.weaken (Dim.weaken (Dim.pushout 60 (λ _ → tt) (fst (twice 59))
              (Dim.sphere 60) (small 61) (Dim.weaken (Dim.sphere 60)))))

        module R = A.Range 58 63 connected dimension (55 , refl) using (chosen; exists; involutive)

      open A public using (Sign)
      open R public using (chosen; exists; involutive)

      module Effect (ι : D →∙ D) (s : Sign ι) where
        private module Action = A.Effect ι s using (fixed; negative)
        open Action public using (fixed)

        abstract
          preserves : (n : ℕ) (u : coHomRed n ℤ/2 D) → coHomFun∙ n ι u ≡ u
          preserves n = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (fixed n f)

          negative : (x : π' 66 D) → fst (π'∘∙Hom 65 ι) x ≡ GroupStr.inv (snd (π'Gr 65 D)) x
          negative = Action.negative 59 65 connected (52 , refl)

          bottom : ∣ ι ∘∙ j ∣₂ ≡ GroupStr.inv (snd (π'Gr 59 D)) ∣ j ∣₂
          bottom = Action.negative 59 59 connected (58 , refl) ∣ j ∣₂

          after : {Y : Pointed₀} (v : D →∙ Y) (x : π' 66 D) →
            fst (π'∘∙Hom 65 (v ∘∙ ι)) x ≡ GroupStr.inv (snd (π'Gr 65 Y)) (fst (π'∘∙Hom 65 v) x)
          after v = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (∘∙-assoc v ι f)
            ∙ cong (fst (π'∘∙Hom 65 v)) (negative ∣ f ∣₂) ∙ presinv (snd (π'∘∙Hom 65 v)) ∣ f ∣₂

          after-bottom : {Y : Pointed₀} (v : D →∙ Y) →
            ∣ (v ∘∙ ι) ∘∙ j ∣₂ ≡ GroupStr.inv (snd (π'Gr 59 Y)) ∣ v ∘∙ j ∣₂
          after-bottom v = cong ∣_∣₂ (∘∙-assoc v ι j)
            ∙ cong (fst (π'∘∙Hom 59 v)) bottom ∙ presinv (snd (π'∘∙Hom 59 v)) ∣ j ∣₂

    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; ∙Π; ∙Π∘∙)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
    open import MarkedTripleRise using (twice)
    open import ThreeCellNormalized using (D; bottom; module Cone; module M)
    open ThreeCellSign using (Sign; chosen; module Effect)
    open import DyadicPowers using (dyadic)
    open ST using (∣_∣₂)

    private
      abstract
        bottom-null : bottom ∘∙ twice 59 ≡ const∙ _ _
        bottom-null = ∘∙-assoc Cone.quotient M.quotient (twice 59)
          ∙ cong (Cone.quotient ∘∙_) M.quotient-null ∙ constantPointed≡ _ (funExt λ _ → snd Cone.quotient)

        square : {Y : Pointed₀} (v : D →∙ Y) → ∙Π (v ∘∙ bottom) (v ∘∙ bottom) ≡ const∙ _ _
        square {Y} v = sym (cong₂ ∙Π (∘∙-idˡ f) (∘∙-idˡ f))
          ∙ sym (∙Π∘∙ 59 (idfun∙ _) (idfun∙ _) f) ∙ ∘∙-assoc v bottom (twice 59)
          ∙ cong (v ∘∙_) bottom-null ∙ constantPointed≡ _ (funExt λ _ → snd v)
          where
          f : S₊∙ 60 →∙ Y
          f = v ∘∙ bottom

    module At {Y : Pointed₀} (γ : π' 66 D) (X₃ : Pointed₀) (d : X₃ →∙ Y) (b : D →∙ X₃) where
      private
        G = π'Gr 65 Y
        module A = GroupStr (snd G)
        module V = GroupTheory G using (invDistr)

      value : (D →∙ X₃) → fst G
      value v = fst (π'∘∙Hom 65 (d ∘∙ v)) γ

      Normal : fst G → Type₀
      Normal h = Σ[ v ∈ (D →∙ X₃) ] (dyadic G 1 (value v) ≡ h)
        × (∣ v ∘∙ bottom ∣₂ ≡ ∣ b ∘∙ bottom ∣₂)
        × ((n : ℕ) (u : coHomRed n ℤ/2 X₃) → coHomFun∙ n v u ≡ coHomFun∙ n b u)

      module Via (ι : D →∙ D) (s : Sign ι) where
        private module I = Effect ι s using (after; after-bottom; fixed)

        abstract
          reading : (n : ℕ) (u : coHomRed n ℤ/2 X₃) →
            coHomFun∙ n (b ∘∙ ι) u ≡ coHomFun∙ n b u
          reading n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            cong ∣_∣₂ (sym (∘∙-assoc f b ι) ∙ I.fixed n (f ∘∙ b))

          base : ∣ (b ∘∙ ι) ∘∙ bottom ∣₂ ≡ ∣ b ∘∙ bottom ∣₂
          base = I.after-bottom b ∙ sym (GroupTheory.invUniqueL (π'Gr 59 X₃)
            {g = ∣ b ∘∙ bottom ∣₂} {h = ∣ b ∘∙ bottom ∣₂} (cong ∣_∣₂ (square b)))

          reverse : dyadic G 1 (value (b ∘∙ ι)) ≡ A.inv (dyadic G 1 (value b))
          reverse = cong (dyadic G 1)
            (cong (λ f → fst (π'∘∙Hom 65 f) γ) (sym (∘∙-assoc d b ι))
              ∙ I.after (d ∘∙ b) γ)
            ∙ sym (V.invDistr _ _)

      abstract
        choose : (h : fst G) →
          (dyadic G 1 (value b) ≡ h) ⊎ (A.inv (dyadic G 1 (value b)) ≡ h) → ST.∥ Normal h ∥₂
        choose h (inl p) = ST.∣ b , p , refl , (λ _ _ → refl) ∣₂
        choose h (inr p) = ST.map (λ { (ι , s) → (b ∘∙ ι) ,
          (Via.reverse ι s ∙ p) , Via.base ι s , Via.reading ι s }) chosen

        normalize : (h : fst G) →
          (dyadic G 1 (value b) ≡ h) ⊎ (A.inv (dyadic G 1 (value b)) ≡ h) → T.∥ Normal h ∥₁
        normalize h p = ST.rec (isProp→isSet T.squash₁) T.∣_∣₁ (choose h p)

  open import Cubical.Data.Sum.Base using (_⊎_)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
  open import DyadicPowers using (dyadic)
  open import ThreeCellNormalized using (D)

  module Target (Y : Pointed₀) (w h : π' 66 Y)
    (orient : (z : π' 66 Y) → dyadic (π'Gr 65 Y) 1 z ≡ w →
      (z ≡ h) ⊎ (GroupStr.inv (snd (π'Gr 65 Y)) z ≡ h))
    (γ : π' 66 D) where
    module At (X₃ : Pointed₀) (d : X₃ →∙ Y) (b : D →∙ X₃) where
      private X = π'Gr 65 Y
      module Choice = ThreeCellOrientation.At γ X₃ d b using (Normal; choose; normalize; value)
      open Choice public using (value; Normal)

      abstract
        choose : dyadic X 2 (value b) ≡ w → ST.∥ Normal h ∥₂
        choose p = Choice.choose h (orient (dyadic X 1 (value b)) p)

        normalize : dyadic X 2 (value b) ≡ w → T.∥ Normal h ∥₁
        normalize p = Choice.normalize h (orient (dyadic X 1 (value b)) p)

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentyBinary using (K)
open import TwentyBinaryChart using (chart; module P)
open import TwentyChosenHalf using (half; double)
open import TwentyChosenGamma using (γ)

private
  module Axis = CyclicHalfOrientation.At {G = X} {H = K} (π'-comm 64 {A = S₊∙ 46})
    P.binary P.put (λ x t → P.read x T.∣ 1 , t ∣₁)
    7 4 refl chart κν² period nonzero half double using (orient)

open Axis public using (orient)
open ThreeCellHalf.Target (S₊∙ 46) κν² half orient γ public using (module At)
