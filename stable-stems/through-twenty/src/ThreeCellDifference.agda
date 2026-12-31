{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCellDifference where

-- The relevant Freudenthal range for the normalized three-cell complex.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected

private module FreudenthalDifference where
  -- Pointed differences of maps out of finite-dimensional complexes.
  -- In the Freudenthal range loop subtraction lifts to a preferred component.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Equiv using (fiber; invEq; retEq)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; rCancel; lCancel; assoc)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (Susp; north; south; merid; toSusp; suspFun)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; ∙Π)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using
    (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; EM→ΩEM+1-hom; isHomogeneousEM)
  open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; _+ₕ∙_)
  import PointedSectionClass
  open import SuspendedClasses using (pointed; step)
  open IsGroupHom
  open ST using (∣_∣₂)

  module At (D X : Pointed₀) (f g : D →∙ X) where
    private σ = toSusp X

    Difference : (D →∙ X) → Type₀
    Difference h = (x : typ D) → σ (fst h x) ≡ σ (fst f x) ∙ sym (σ (fst g x))

    module Range (m d : ℕ) (c : isConnected (3 + m) (typ X))
      (dim : Dimension ℓ-zero d (typ D)) (r : 2 + d ≤ (2 + m) + (2 + m)) where
      private
        conn : isConnectedFun (2 + d) σ
        conn = isConnectedFun≤ (2 + d) _ σ r (isConnectedσ (suc m) {A = X} c)

        P : typ D → Type₀
        P x = fiber σ (σ (fst f x) ∙ sym (σ (fst g x)))

        module Sections = PointedSectionClass.At dim P
          (λ x → conn _) (λ u → fst (u (pt D)) ≡ pt X)
          (λ u → isConnectedPath 2 (isConnectedSubtr' m 3 c) _ _) using (chosen)

      abstract
        chosen : ST.∥ Σ[ h ∈ (D →∙ X) ] Difference h ∥₂
        chosen = ST.map (λ { (u , p) → ((λ x → fst (u x)) , p) , (λ x → snd (u x)) })
          Sections.chosen

        exists : T.∥ Σ[ h ∈ (D →∙ X) ] Difference h ∥₁
        exists = ST.rec (isProp→isSet T.squash₁) T.∣_∣₁ chosen

        reflect : (u v : D →∙ X) → ((x : typ D) → σ (fst u x) ≡ σ (fst v x)) →
          ∣ u ∣₂ ≡ ∣ v ∣₂
        reflect u v q = T.rec (ST.squash₂ _ _) (λ s →
          pointed (isConnectedSubtr' m 3 c) u v (funExt λ x → fst (s x)))
          (dim Q (λ x → isConnectedCong (suc d) σ conn (q x)))
          where
          Q : typ D → Type₀
          Q x = fiber (cong σ) (q x)

        unique : (h k : D →∙ X) → Difference h → Difference k → ∣ h ∣₂ ≡ ∣ k ∣₂
        unique h k a b = reflect h k (λ x → a x ∙ sym (b x))

    module Effect (h : D →∙ X) (p : Difference h) where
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

            subtract : (x : typ D) → fst a (fst h x) ≡ fst a (fst f x) ∙ sym (fst a (fst g x))
            subtract x = sym (read _) ∙ cong (cong adj) (p x)
              ∙ cong-∙ adj _ _ ∙ cong₂ _∙_ (read _) (cong sym (read _))

        abstract
          map-read : (n : ℕ) (v : S₊∙ (suc n) →∙ X) (x : S₊ (suc n)) →
            cong (fst (suspMap n v)) (toSusp (S₊∙ (suc n)) x) ∙ refl ≡ σ (fst v x)
          map-read n v x = sym (rUnit _) ∙ cong-∙ (fst (suspMap n v))
            (merid x) (sym (merid (pt (S₊∙ (suc n)))))
            ∙ cong (σ (fst v x) ∙_) (cong sym (cong σ (snd v)
              ∙ rCancel (merid (pt X)))) ∙ sym (rUnit _)

          cancel-susp : (n : ℕ) (u : S₊∙ (suc n) →∙ D) →
            ∙Π (suspMap n (h ∘∙ u)) (suspMap n (g ∘∙ u)) ≡ suspMap n (f ∘∙ u)
          cancel-susp n u = ΣPathP (funExt path , refl)
            where
            add : (x : S₊ (suc n)) → σ (fst h (fst u x)) ∙ σ (fst g (fst u x)) ≡ σ (fst f (fst u x))
            add x = cong (_∙ σ (fst g (fst u x))) (p (fst u x)) ∙ sym (assoc _ _ _)
              ∙ cong (σ (fst f (fst u x)) ∙_) (lCancel _) ∙ sym (rUnit _)
            path : (x : S₊ (2 + n)) →
              fst (∙Π (suspMap n (h ∘∙ u)) (suspMap n (g ∘∙ u))) x ≡ fst (suspMap n (f ∘∙ u)) x
            path north = refl
            path south = refl
            path (merid x i) j =
              (cong₂ _∙_ (map-read n (h ∘∙ u) x) (map-read n (g ∘∙ u) x) ∙ add x) j i

      module Reading (m n : ℕ) (c : isConnected (2 + m) (typ X)) (r : 2 + n ≤ m + suc m) where
        private
          module A = GroupStr (snd (π'Gr n X))
          post = λ (v : D →∙ X) → fst (π'∘∙Hom n v)

        abstract
          add : (x : π' (suc n) D) → post h x A.· post g x ≡ post f x
          add = let e = step X m n c r in ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            sym (retEq (fst e) _) ∙ cong (invEq (fst e))
              (pres· (snd e) ∣ h ∘∙ u ∣₂ ∣ g ∘∙ u ∣₂ ∙ cong ∣_∣₂ (cancel-susp n u))
              ∙ retEq (fst e) _

          after : (x : π' (suc n) D) → post h x ≡ post f x A.· A.inv (post g x)
          after x = sym (A.·IdR _) ∙ cong (post h x A.·_) (sym (A.·InvR _))
            ∙ A.·Assoc _ _ _ ∙ cong (A._· A.inv (post g x)) (add x)

      abstract
        pull : (n : ℕ) (u : coHomRed n ℤ/2 X) →
          coHomFun∙ n h u ≡ coHomFun∙ n f u +ₕ∙ coHomFun∙ n g u
        pull n = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          let e = Iso-EM-ΩEM+1 {G = ℤ/2} n
              a : X →∙ Ω (EM∙ ℤ/2 (suc n))
              a = (λ x → Iso.fun e (fst v x)) , cong (Iso.fun e) (snd v) ∙ EM→ΩEM+1-0ₖ n
          in cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) (funExt λ x →
            isoFunInjective e _ _ (Loop.subtract a x
              ∙ cong (fst a (fst f x) ∙_) (sym (symConst-ℤ/2 (suc n) _ _))
              ∙ sym (EM→ΩEM+1-hom n _ _))))

        natural : {Y : Pointed₀} (v : X →∙ Y) (x : typ D) →
          toSusp Y (fst v (fst h x)) ≡ toSusp Y (fst v (fst f x)) ∙ sym (toSusp Y (fst v (fst g x)))
        natural {Y} v x = sym (nat _) ∙ cong (cong (suspFun (fst v))) (p x)
          ∙ cong-∙ (suspFun (fst v)) _ _ ∙ cong₂ _∙_ (nat _) (cong sym (nat _))
          where
          nat : (a : typ X) → cong (suspFun (fst v)) (σ a) ≡ toSusp Y (fst v a)
          nat a = cong-∙ (suspFun (fst v)) (merid a) (sym (merid (pt X)))
            ∙ cong (merid (fst v a) ∙_) (cong sym (cong merid (snd v)))

  -- Any target in the same range detects equality after applying σ.
  -- Consequently a map killing the difference of the two inputs also kills
  -- the chosen lift. No compatibility of the pointwise homotopy at the
  -- basepoint is required.
  module Target {D X : Pointed₀} (f g h : D →∙ X) (p : At.Difference D X f g h)
    (m d : ℕ) (dim : Dimension ℓ-zero d (typ D)) (r : 2 + d ≤ (2 + m) + (2 + m))
    {Y : Pointed₀} (c : isConnected (3 + m) (typ Y)) (v : X →∙ Y) where
    private
      module A = At D Y (v ∘∙ f) (v ∘∙ g) using (module Range; Difference)
      module B = A.Range m d c dim r using (unique)
      module E = At.Effect D X f g h p using (natural)

    abstract
      post : A.Difference (v ∘∙ h)
      post = E.natural v

      compare : (k : D →∙ Y) → A.Difference k → ∣ v ∘∙ h ∣₂ ≡ ∣ k ∣₂
      compare k q = B.unique _ _ post q

      null : ∣ v ∘∙ f ∣₂ ≡ ∣ v ∘∙ g ∣₂ → ∣ v ∘∙ h ∣₂ ≡ ∣ const∙ D Y ∣₂
      null e = T.rec (ST.squash₂ _ _) (λ t → compare (const∙ D Y) (λ x →
        rCancel (merid (pt Y)) ∙ sym (rCancel (toSusp Y (fst v (fst f x))))
        ∙ cong (λ u → toSusp Y (fst v (fst f x)) ∙ sym (toSusp Y (fst u x))) t))
        (Iso.fun ST.PathIdTrunc₀Iso e)

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit; tt)
open import ThreeCellNormalized using (D; module Stage)
open import MarkedTripleRise using (twice)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
private module Diff = FreudenthalDifference using (module At; module Target)

private
  abstract
    small : (n : ℕ) → Dim.Dimension ℓ-zero n Unit
    small n P con = T.map (λ x → λ { tt → x }) (Dim.inhabited (isConnectedSubtr' n 1 (con tt)))

    dimension : Dim.Dimension ℓ-zero 63 (typ D)
    dimension = Dim.pushout 62 (λ _ → tt) (fst Stage.c) (Dim.sphere 62) (small 63)
      (Dim.weaken (Dim.weaken (Dim.pushout 60 (λ _ → tt) (fst (twice 59))
        (Dim.sphere 60) (small 61) (Dim.weaken (Dim.sphere 60)))))

module At (X : Pointed₀) (c : isConnected 40 (typ X)) (f g : D →∙ X) where
  private
    module A = Diff.At D X f g using (module Effect; module Range; Difference)
    module R = A.Range 37 63 c dimension (13 , refl) using (chosen; exists; unique)
  open A public using (Difference)
  open R public using (chosen; exists; unique)

  module Effect (h : D →∙ X) (p : Difference h) where
    private module E = A.Effect h p using (module Reading; natural; pull)
    open E public using (pull; natural)
    open E.Reading 38 65 c (10 , refl) public using (after)
    open E.Reading 38 59 c (16 , refl) public using () renaming (after to after-bottom)
    open Diff.Target f g h p 37 63 dimension (13 , refl) public using (post; compare; null)
