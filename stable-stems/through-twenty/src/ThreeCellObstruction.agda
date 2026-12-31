{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThreeCellObstruction where

-- A primary bottom class with its oriented tracks tests the last
-- attaching map in a four-cell complex. Every representative of ν²
-- with the two Hopf detections changes the answer.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module FourthSquareHopf where
  -- The secondary operation detects ν². Its restriction to the second
  -- cone has exactly one surviving term, the fourth square of the
  -- coefficient read on the first cone.

  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

  private module ConeNullComparison where
    -- A chosen null of p ∘ v maps the suspension of the source of v
    -- to the cofiber of p. On a smaller attaching map f this compares
    -- the resulting bottom coefficient with the cone on f.

    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun∙)
    open import Cubical.HITs.Pushout.Base using (inl; inr; push)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙; cofiber-extension∙)
    open IsGroupHom

    module At {A B C : Pointed₀} (p : A →∙ B) (v : C →∙ A)
      (e : (x : typ C) → fst p (fst v x) ≡ pt B) where
      module L = PointedArrow p using (Cofiber; quotient)

      private
        raw : Susp (typ C) → typ L.Cofiber
        raw north = inr (pt B)
        raw south = inl tt
        raw (merid x i) = (cong (fst L.quotient) (sym (e x)) ∙ sym (push (fst v x))) i

        flip : Susp (typ C) → Susp (typ C)
        flip north = south
        flip south = north
        flip (merid x i) = merid x (~ i)

        swap : Susp∙ (typ C) →∙ Susp∙ (typ C)
        swap = flip , sym (merid (pt C))

      cone : Susp∙ (typ C) →∙ L.Cofiber
      cone = raw , sym (push (pt A) ∙ cong (fst L.quotient) (snd p))

      private
        commutes : (w : Susp (typ C)) →
          fst (connecting∙ (fst p)) (raw w) ≡ fst (suspFun∙ (fst v)) (flip w)
        commutes north = refl
        commutes south = refl
        commutes (merid x i) j = (cong-∙ (fst (connecting∙ (fst p)))
          (cong (fst L.quotient) (sym (e x))) (sym (push (fst v x))) ∙ sym (lUnit _)) j i

      module AtDegree (G : AbGroup ℓ-zero) (n : ℕ) where
        module D = LES.Sequence p G n using (module S; connecting)
        private module F = Exact.Functor G (suc n) using (compose; homotopy)

        abstract
          vanishes : (w : coHomRed n G A) → coHomFun∙ n v w ≡ 0ₕ∙ n
            → coHomFun∙ (suc n) cone (fst D.connecting w) ≡ 0ₕ∙ (suc n)
          vanishes w zero =
            F.compose cone (connecting∙ (fst p)) x
            ∙ F.homotopy _ (suspFun∙ (fst v) ∘∙ swap) commutes x
            ∙ sym (F.compose swap (suspFun∙ (fst v)) x)
            ∙ cong (coHomFun∙ (suc n) swap)
                (D.S.up-natural v w ∙ cong (fst D.S.up) zero ∙ pres1 (snd D.S.up))
            ∙ pres1 (snd (coHomHom∙ (suc n) swap))
            where
            x : coHomRed (suc n) G (Susp∙ (typ A))
            x = fst D.S.up w

      module Along {X Y : Pointed₀} (f : X →∙ Y) (i : X →∙ C) (y : Y →∙ A)
        (s : (x : typ X) → fst v (fst i x) ≡ fst y (fst f x)) where
        module F = PointedArrow f using (Cofiber)

        extend : F.Cofiber →∙ B
        extend = cofiber-extension∙ (fst f) (pt B) (λ b → fst p (fst y b))
          (λ x → sym (e (fst i x)) ∙ cong (fst p) (s x))

        private
          paste : (a b : typ A) (q : pt B ≡ fst p a) (r : a ≡ b) →
            PathP (λ j → Path (typ L.Cofiber) (inr (pt B)) (push b j)) (cong (fst L.quotient) q ∙ sym (push a))
              (cong (fst L.quotient) (q ∙ cong (fst p) r))
          paste a b q r = J (λ b r →
              PathP (λ j → Path (typ L.Cofiber) (inr (pt B)) (push b j)) (cong (fst L.quotient) q ∙ sym (push a))
                (cong (fst L.quotient) (q ∙ cong (fst p) r)))
            (subst (λ z → PathP (λ j → Path (typ L.Cofiber) (inr (pt B)) (push a j))
              (cong (fst L.quotient) q ∙ sym (push a)) (cong (fst L.quotient) z)) (rUnit q)
              (λ j → compPath-filler (cong (fst L.quotient) q) (sym (push a)) (~ j))) r

          on-cone : (t : typ F.Cofiber) →
            fst cone (fst (suspFun∙ (fst i)) (fst (connecting∙ (fst f)) t))
            ≡ fst L.quotient (fst extend t)
          on-cone (inl tt) = refl
          on-cone (inr b) = push (fst y b)
          on-cone (push a k) j = paste _ _ (sym (e (fst i a))) (s a) j k

        abstract
          compare : (G : AbGroup ℓ-zero) (n : ℕ) (u : coHomRed n G L.Cofiber) →
            coHomFun∙ n (connecting∙ (fst f)) (coHomFun∙ n (suspFun∙ (fst i)) (coHomFun∙ n cone u))
            ≡ coHomFun∙ n extend (coHomFun∙ n L.quotient u)
          compare G n u = cong (coHomFun∙ n (connecting∙ (fst f))) (H.compose (suspFun∙ (fst i)) cone u)
            ∙ H.compose (connecting∙ (fst f)) _ u
            ∙ H.homotopy _ (L.quotient ∘∙ extend) on-cone u ∙ sym (H.compose extend L.quotient u)
            where module H = Exact.Functor G n

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Order using (<→≢)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using
    (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using
    (SqRed⁺; SqRed⁺-natural; SqRed⁺-standard-suspension)
  import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
  open import AdemSquareDomain using (A; p; h₂; h₄; h₅; module L)
  open import AdemReference using (U)
  open import NormalizedFourthSquare using (Class; Boundary; module D; Ξ)

  import FourthSquareRelation as Relation
  import HopfReader
  open IsGroupHom

  module At (f : S₊∙ 63 →∙ S₊∙ 60) (g : S₊∙ 66 →∙ S₊∙ 63)
    (first : HopfReader.At.Detects 60 4 63 f) (last : HopfReader.At.Detects 63 4 66 g) where
    module C = PointedArrow g using (Cofiber; quotient)
    module F = PointedArrow f
    private
      module G = Cells.At 65 62 g using (vanishes)
      module S = LES.Suspension ℤ/2 63
      module H = Exact.Functor ℤ/2 64
      W = Susp∙ (typ C.Cofiber)

      abstract
        gap₆₀ : (x : coHomRed 60 ℤ/2 C.Cofiber) → x ≡ 0ₕ∙ 60
        gap₆₀ = G.vanishes 58 (<→≢ (6 , refl)) (<→≢ (2 , refl))

        gap₆₂ : (x : coHomRed 62 ℤ/2 W) → x ≡ 0ₕ∙ 62
        gap₆₂ x = sym (S₀.up-down x)
          ∙ cong (fst S₀.up) (G.vanishes 59 (<→≢ (5 , refl)) (<→≢ (1 , refl)) _)
          ∙ pres1 (snd S₀.up)
          where module S₀ = LES.Suspension ℤ/2 61

        gap₆₅ : (x : coHomRed 65 ℤ/2 W) → x ≡ 0ₕ∙ 65
        gap₆₅ x = sym (S₀.up-down x)
          ∙ cong (fst S₀.up) (G.vanishes 62 (<→≢ (2 , refl)) (λ e → <→≢ (0 , refl) (sym e)) _)
          ∙ pres1 (snd S₀.up)
          where module S₀ = LES.Suspension ℤ/2 64

        suspended : (x : coHomRed 64 ℤ/2 W) →
          ¬ (coHomFun∙ 64 (suspFun∙ (fst C.quotient)) x ≡ 0ₕ∙ 64) →
          ¬ (SqRed⁺ 64 4 x ≡ 0ₕ∙ 68)
        suspended x nz zero = last (fst S.down x)
          (λ z → nz (cong (coHomFun∙ 64 (suspFun∙ (fst C.quotient))) (sym (S.up-down x))
            ∙ S.up-natural C.quotient _ ∙ cong (fst S.up) z ∙ pres1 (snd S.up)))
          (D₀.up-injective (sym (SqRed⁺-standard-suspension 63 4 (fst S.down x))
            ∙ cong (SqRed⁺ 64 4) (S.up-down x) ∙ zero ∙ sym (pres1 (snd D₀.up))))
          where module D₀ = LES.Suspension ℤ/2 67

    module On (y : S₊∙ 60 →∙ A) (v : C.Cofiber →∙ A)
      (s : v ∘∙ C.quotient ≡ y ∘∙ f) (nz : ¬ (∣ p ∘∙ y ∣₂ ≡ 0ₕ∙ 60)) where
      private
        module Over (e : p ∘∙ v ≡ const∙ _ _) where
          module M = ConeNullComparison.At p v (λ x i → fst (e i) x)
          module N = M.Along f C.quotient y (λ x i → fst (s i) x) using (compare; extend)
          x : coHomRed 64 ℤ/2 W
          x = coHomFun∙ 64 M.cone h₄

          abstract
            visible : ¬ (coHomFun∙ 64 (suspFun∙ (fst C.quotient)) x ≡ 0ₕ∙ 64)
            visible q = first ∣ N.extend ∣₂
              (λ r → nz (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 60) refl) ∙ r))
              (sym (SqRed⁺-natural 60 4 N.extend ∣ idfun∙ U ∣₂
                ∙ cong (SqRed⁺ 60 4) (cong ∣_∣₂ (∘∙-idʳ N.extend)))
              ∙ cong (coHomFun∙ 64 N.extend) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 64) refl))
              ∙ sym (N.compare ℤ/2 64 h₄)
              ∙ cong (coHomFun∙ 64 (connecting∙ (fst f))) q
              ∙ pres1 (snd (coHomHom∙ 64 (connecting∙ (fst f)))))

            reading : coHomFun∙ 68 M.cone Ξ ≡ SqRed⁺ 64 4 x
            reading = Relation.natural M.cone h₂ h₄ h₅
              ∙ cong₂ (λ a b → Relation.row a x b) (gap₆₂ _) (gap₆₅ _)
              ∙ Relation.single x

      abstract
        detects : (z : Class) → Boundary z → ¬ (coHomFun∙ 67 v z ≡ 0ₕ∙ 67)
        detects z bd zero = T.rec Empty.isProp⊥ (λ e → suspended (Over.x e) (Over.visible e)
          (sym (Over.reading e) ∙ cong (coHomFun∙ 68 (Over.M.cone e)) (sym bd)
            ∙ Over.M.AtDegree.vanishes e ℤ/2 67 z zero))
          (Iso.fun ST.PathIdTrunc₀Iso (gap₆₀ ∣ p ∘∙ v ∣₂))

private module SecondaryPairing where
  -- Read a degree n+1 cohomology class on πₙ of a lower-dimensional space.
  -- The two adjacent gaps make the lift independent of the nullhomotopy.
  -- The result is a homomorphism, with representative-level evaluation.

  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)

  private module SecondarySphereBinary where
    -- Above the last homotopy group of a space, the fibre of a
    -- mod-two class in degree n+1 has a single binary coordinate in degree n.

    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)

    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; isSurjective; isInjective; bijIso)
    open import Cubical.Algebra.Group.MorphismProperties using
      (invGroupEquiv; BijectionIsoToGroupEquiv; compGroupEquiv)
    open import Cubical.HITs.Sn using (sphereElim)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'; 1π')
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    import HopfInvariantOne.Geometry.InitialCoordinateParity as Read
    open IsGroupHom

    module At (k : ℕ) {A : Pointed₀} (h : A →∙ EM∙ ℤ/2 (2 + k))
      (truncated : isOfHLevel (2 + k) (typ A)) where
      module L = π'LES h
      X = π'Gr k (fiber∙ h)
      private
        abstract
          vanishes : (n : ℕ) {Y : Pointed₀} → isOfHLevel (2 + n) (typ Y) →
            (u : π' (suc n) Y) → u ≡ 1π' (suc n)
          vanishes n {Y} t = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (constantPointed≡ u
            (funExt (sphereElim n (λ x → isOfHLevelPath' (suc n) t (fst u x) (pt Y)) (snd u))))

          onto : isSurjective (L.B→fib k)
          onto x = L.Ker-fib→A⊂Im-B→fib k x (vanishes k {A} truncated _)

          mono : isInjective (L.B→fib k)
          mono y t = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
            ∙ cong (fst (L.A→B (suc k))) (vanishes (suc k) {A} (isOfHLevelSuc _ truncated) v)
            ∙ pres1 (snd (L.A→B (suc k))) }) (L.Ker-B→fib⊂Im-A→B k y t)

      abstract
        chart : GroupEquiv X (AbGroup→Group ℤ/2)
        chart = compGroupEquiv (invGroupEquiv (BijectionIsoToGroupEquiv
          (bijIso (L.B→fib k) mono onto))) (Read.Sphere.coefficient k)

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquiv→GroupHom; isSetGroupHom; compGroupHom)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
  module Binary = SecondarySphereBinary using (module At)
  open import ThreeCellVanishing using (same)

  module At (k : ℕ) {A X : Pointed₀} (truncated : isOfHLevel (2 + k) (typ A))
    (low : (x : coHomRed (suc k) ℤ/2 X) → x ≡ 0ₕ∙ (suc k))
    (high : (x : coHomRed (2 + k) ℤ/2 X) → x ≡ 0ₕ∙ (2 + k))
    (a : X →∙ A) where
    K = EM∙ ℤ/2 (2 + k)
    Test = GroupHom (π'Gr k X) (AbGroup→Group ℤ/2)

    module AtMap (h : A →∙ K) where
      module B = Binary.At k h truncated using (chart)
      Null = h ∘∙ a ≡ const∙ _ _
      abstract
        exists : T.∥ Null ∥₁
        exists = Iso.fun ST.PathIdTrunc₀Iso (high ∣ h ∘∙ a ∣₂)

      read : Null → Test
      read t = compGroupHom (π'∘∙Hom k (PointedLift.pointed-lift h a t))
        (GroupEquiv→GroupHom B.chart)

      abstract
        independent : (t t′ : Null) → read t ≡ read t′
        independent t t′ = T.rec (isSetGroupHom _ _) (cong read) (same ℤ/2 (suc k) low t t′)

      choose : T.∥ Null ∥₁ → Test
      choose = T.rec→Set isSetGroupHom read independent

    test : coHomRed (2 + k) ℤ/2 A → Test
    test = ST.rec isSetGroupHom (λ h → AtMap.choose h (AtMap.exists h))

    abstract
      computes : (h : A →∙ K) (t : AtMap.Null h) → test ∣ h ∣₂ ≡ AtMap.read h t
      computes h t = cong (AtMap.choose h) (T.squash₁ (AtMap.exists h) T.∣ t ∣₁)

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (retEq; invEq)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'; 1π')
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import SuspendedProjectiveClass using (K)
open import ThreeCellNormalized using (D; bottom; x; live; null₂; null₄)
open import ThreeCellVanishing using (same; above)
open import AdemSquareDomain using (A; p; fifth; module With) renaming (level to truncation)
open import NormalizedFourthSquare using (Class; Boundary)

import HopfReader

open IsGroupHom

Test : Type
Test = GroupHom (π'Gr 65 D) (AbGroup→Group ℤ/2)

private
  Last = fifth ∘∙ x ≡ const∙ _ _

  abstract
    exists : T.∥ Last ∥₁
    exists = Iso.fun ST.PathIdTrunc₀Iso (above 63 (1 , refl) ∣ fifth ∘∙ x ∣₂)

  module Via (l : Last) where
    module V = With x null₂ null₄ l using (point; reads)
    module M = SecondaryPairing.At 65 (isOfHLevelSuc 66 truncation) (above 64 (2 , refl)) (above 65 (3 , refl)) V.point

    abstract
      sees : ¬ (∣ p ∘∙ (V.point ∘∙ bottom) ∣₂ ≡ 0ₕ∙ 60)
      sees q = live (cong ∣_∣₂ (sym (cong (_∘∙ bottom) V.reads)
        ∙ ∘∙-assoc p V.point bottom) ∙ q)

  abstract
    independent : (z : Class) (l l′ : Last) → Via.M.test l z ≡ Via.M.test l′ z
    independent z l l′ = T.rec (isSetGroupHom _ _) (cong (λ w → Via.M.test w z))
      (same ℤ/2 64 (above 62 (0 , refl)) l l′)

  select : (z : Class) → T.∥ Last ∥₁ → Test
  select z = T.rec→Set isSetGroupHom (λ w → Via.M.test w z) (independent z)

test : Class → Test
test z = select z exists

module On (f : S₊∙ 63 →∙ S₊∙ 60) (g : S₊∙ 66 →∙ S₊∙ 63)
  (first : HopfReader.At.Detects 60 4 63 f) (last : HopfReader.At.Detects 63 4 66 g) where
  marker : π' 66 D
  marker = ∣ (bottom ∘∙ f) ∘∙ g ∣₂

  private
    module C = PointedArrow g
      using (Cofiber; quotient; specified-extension; specified-extension-codomain)
    module H = FourthSquareHopf.At f g first last using (module On)

    module For (l : Last) (h : A →∙ K 67) (bd : Boundary ∣ h ∣₂) where
      open Via l
      module P = M.AtMap h using (module B; Null; exists)
      module Over (t : P.Null) where
        module U = PointedLift h V.point t using (lift-square; pointed-lift; projection)
        j = U.projection
        b = U.pointed-lift
        u = b ∘∙ (bottom ∘∙ f)
        e = fst P.B.chart

        abstract
          obstruction : ¬ (u ∘∙ g ≡ const∙ _ _)
          obstruction s = H.On.detects (V.point ∘∙ bottom) v eq sees ∣ h ∣₂ bd zero
            where
            w : C.Cofiber →∙ fiber∙ h
            w = C.specified-extension u s
            v : C.Cofiber →∙ A
            v = j ∘∙ w
            eq : v ∘∙ C.quotient ≡ (V.point ∘∙ bottom) ∘∙ f
            eq = ∘∙-assoc j w C.quotient ∙ cong (j ∘∙_) (C.specified-extension-codomain u s)
              ∙ sym (∘∙-assoc j b (bottom ∘∙ f))
              ∙ cong (_∘∙ (bottom ∘∙ f)) U.lift-square ∙ sym (∘∙-assoc V.point bottom f)
            zero : coHomFun∙ 67 v ∣ h ∣₂ ≡ 0ₕ∙ 67
            zero = cong ∣_∣₂ (constantPointed≡ (h ∘∙ v) (funExt λ z → snd (fst w z)))

          read : ¬ (fst (M.test ∣ h ∣₂) marker ≡ fzero)
          read z = T.rec Empty.isProp⊥ obstruction (Iso.fun ST.PathIdTrunc₀Iso
            (cong ∣_∣₂ (∘∙-assoc b (bottom ∘∙ f) g)
            ∙ sym (retEq e _) ∙ cong (invEq e)
              (sym (cong (λ m → fst m marker) (M.computes h t)) ∙ z ∙ sym (pres1 (snd P.B.chart)))
            ∙ retEq e (1π' 66)))

      abstract
        run : ¬ (fst (M.test ∣ h ∣₂) marker ≡ fzero)
        run z = T.rec Empty.isProp⊥ (λ t → Over.read t z) P.exists

  abstract
    evaluates : (z : Class) → Boundary z → ¬ (fst (test z) marker ≡ fzero)
    evaluates = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → Empty.isProp⊥)) λ h bd z →
      T.rec Empty.isProp⊥ (λ l → For.run l h bd
        (cong (λ c → fst (select ∣ h ∣₂ c) marker) (T.squash₁ T.∣ l ∣₁ exists) ∙ z)) exists
