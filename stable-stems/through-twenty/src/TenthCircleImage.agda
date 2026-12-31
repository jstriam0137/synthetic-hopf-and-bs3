{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TenthCircleImage where

-- The incidence-ten pair. Restrict the mod-five detector from
-- the entire circle bundle to the nineteen-skeleton. Its projection
-- excludes every spherical degree prime to five, so the attaching
-- map of the twenty-cell brings twice each class down one stage.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected

private module BocksteinSquare where
  -- A nonzero cup-square of a torsion class produces a detector one
  -- degree lower. It maps every sphere trivially and remains nontrivial
  -- after restriction along a sufficiently connected map.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; module PlusBis)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊; ptSn; sphereElim)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.ZCohomology.Base
  open import Cubical.ZCohomology.Properties using (is2ConnectedKn; Kn→ΩKn+10ₖ)
  open import Cubical.ZCohomology.GroupStructure using (0ₖ; 0ₕ; _+ₖ_)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ; rightDistr-⌣ₖ)
  open import StemSeven.JamesPowers using (mul; mulK; represented)
  open import CellObstruction using (Null)
  import CoefficientFibre
  open PlusBis
  open S using (∣_∣₂)

  module At (a r : ℕ) where
    n = 3 + a
    N = (2 + a) + (2 + a)
    d = 2 + N
    p = suc r
    module A = CoefficientFibre.At N using (module For; down; e; power; up)
    module B = A.For r
    open B using (F)
    private
      P : Type₀
      P = Σ[ z ∈ coHomK n ] mulK p z ≡ 0ₖ n

      abstract
        level : isOfHLevel (2 + n) P
        level = isOfHLevelΣ (2 + n) (Tr.isOfHLevelTrunc _) λ _ →
          isOfHLevelPath _ (Tr.isOfHLevelTrunc _) _ _

        scalar : (k : ℕ) (u v : coHomK n) → mulK k (u ⌣ₖ v) ≡ mulK k u ⌣ₖ v
        scalar zero u v = sym (0ₖ-⌣ₖ n n v)
        scalar (suc k) u v = cong ((u ⌣ₖ v) +ₖ_) (scalar k u v)
          ∙ sym (rightDistr-⌣ₖ n n u _ v)

      cup : P → typ F
      cup (u , t) = A.up (u ⌣ₖ u) , A.power p _ ∙ cong A.up
        (scalar p u u ∙ cong (_⌣ₖ u) t ∙ 0ₖ-⌣ₖ n n u) ∙ Kn→ΩKn+10ₖ d

      abstract
        on-sphere : (h : S₊ (suc N) → P) → Null (cup ∘ h)
        on-sphere h = T.∣ cup (h (ptSn _)) , funExt (λ x → cong cup (const x)) ∣₁
          where
          arith : suc a + (suc n) ≡ suc N
          arith = solveℕ!
          const : (x : S₊ (suc N)) → h x ≡ h (ptSn _)
          const = sphereElim N (λ x → subst (λ k → isOfHLevel k (h x ≡ h (ptSn _)))
            (cong (λ k → k) arith)
            (isOfHLevelPlus (suc a) (isOfHLevelPath' (suc n) level _ _))) refl

    module On {X : Type₀} (f : X → coHomK n)
      (small : mul p ∣ f ∣₂ ≡ 0ₕ n) (nonzero : ¬ (∣ f ∣₂ ⌣ ∣ f ∣₂ ≡ 0ₕ d)) where
      Witness : Type₀
      Witness = (x : X) → mulK p (f x) ≡ 0ₖ n
      abstract
        witnesses : T.∥ Witness ∥₁
        witnesses = T.map funExt⁻ (Iso.fun S.PathIdTrunc₀Iso (sym (represented n p f) ∙ small))

      module With (t : Witness) where
        value : X → typ F
        value x = cup (f x , t x)

        abstract
          vanishes : (w : S₊ (suc N) → X) → Null (value ∘ w)
          vanishes w = on-sphere λ z → f (w z) , t (w z)

          detects : ¬ Null value
          detects = T.rec Empty.isProp⊥ λ { (z , e) → nonzero
            (cong ∣_∣₂ (funExt λ x → sym (Iso.ret A.e (f x ⌣ₖ f x))
              ∙ cong (A.down ∘ fst) (funExt⁻ e x))
            ∙ Tr.rec (S.squash₂ _ _) (λ q → cong ∣_∣₂ (funExt λ _ → q))
              (fst (isConnectedPath 1 (is2ConnectedKn (suc N)) (A.down (fst z)) (0ₖ d)))) }

          restrict : {Y : Type₀} (i : Y → X) → isConnectedFun d i → ¬ Null (value ∘ i)
          restrict i conn z = detects (T.map (λ { (v , e) → v , funExt
            (Iso.inv (elim.isIsoPrecompose i d (λ x → (value x ≡ v) ,
              isOfHLevelPath' d B.trunc _ _) conn) (funExt⁻ e)) }) z)

private module CircleLiftComparison where
  -- An m-fold image bound on the model persists after evaluation,
  -- both directly and after double suspension of the smaller skeleton.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (suspFun; suspFun∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (isInIm; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfKernel.AttachmentKernel using (post-surjective)
  open import StemSeven.MooreJamesCell using (R)
  open import StemSeven.TorsionTransfer using (Inverse)
  open import RelativeMultiple using (Divisible)
  import DetectDivision
  import CircleReadback
  import SuspendedCircleReach

  module At (n : ℕ) {B W : Pointed₀} (i : B →∙ W) (u : typ W → R)
    (conn : isConnectedFun (4 + n + 1) u) where
    N = 3 + n
    X : Pointed₀
    X = R , u (pt W)
    f : W →∙ X
    f = u , refl
    H = π'Gr N X
    G = π'Gr (4 + n) (S₊∙ 3)
    h = π'∘∙Hom N f
    j = π'∘∙Hom N i
    module A = CircleReadback.On n X (idfun _) isConnectedId
    module E = SuspendedCircleReach.From (1 + n) (u ∘ fst i) using (Y; read; represents)
    e = GroupEquiv→GroupHom A.equivalence
    direct = compGroupHom (compGroupHom j h) e

    module AtMultiple (m : ℕ) (bound : (x : fst (π'Gr N W)) →
      T.∥ Σ[ y ∈ fst (π'Gr N B) ] fst h (fst j y) ≡ pos m ℤ[ H ]· fst h x ∥₁) where
      private
        abstract
          onto : isSurjective (compGroupHom h e)
          onto x = T.map (λ { (v , t) → v , cong (fst e) t ∙ secEq (fst A.equivalence) x })
            (post-surjective N f conn (invEq (fst A.equivalence) x))

          image : (x : fst G) → isInIm direct (pos m ℤ[ G ]· x)
          image x = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , s) → w ,
            cong (fst e) s ∙ homPresℤ· e _ (pos m) ∙ cong (pos m ℤ[ G ]·_) t }) (bound v) }) (onto x)

          twice : (x : fst (π'Gr N B)) → isInIm E.read (fst direct x)
          twice = S.elim (λ _ → isProp→isSet T.squash₁) λ v →
            T.∣ S.∣ suspFun∙ (suspFun (fst v)) ∣₂ , E.represents (fst v)
              ∙ A.natural (f ∘∙ (i ∘∙ v)) ∣₁

          second : (x : fst G) → isInIm E.read (pos m ℤ[ G ]· x)
          second x = T.rec T.squash₁ (λ { (v , t) → subst (isInIm E.read) t (twice v) }) (image x)

      abstract
        divide : (p : ℕ) → Inverse p m → Divisible p (π'Gr N B) → Divisible p G
        divide p t = DetectDivision.At.along G (π'-comm N {A = S₊∙ 3}) p direct m t image

        suspended : (p : ℕ) → Inverse p m → Divisible p (π'Gr (5 + n) E.Y) → Divisible p G
        suspended p t = DetectDivision.At.along G (π'-comm N {A = S₊∙ 3}) p E.read m t second

private module SphericalObstruction where
  -- The two last cells of a filtration. A non-spherical detector on
  -- the lower cell and the incidence of the upper cell together give
  -- a bound on the image modulo the preceding skeleton.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-suc; +-zero)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
  open import StemSeven.CellCollapse using (collapse)
  open import CellObstruction using (Null; free; pointed; Degree; Period)
  import IncidenceDivisor
  import FibreConeExcision
  open S using (∣_∣₂)

  module At (n : ℕ) {A : Type₀} (a : S₊ (suc n) → A) (c : isConnected 3 A)
    (dim : Dimension ℓ-zero (suc n) A) where
    N = suc n
    X = S₊∙ (suc N)
    B : Pointed₀
    B = A , a (ptSn N)
    module R = Rotation {A = S₊∙ N} {B} (a , refl)
      using (module C; from-suspension; from-to; to-suspension)
    W = R.C.Cofiber
    i = π'∘∙Hom N R.C.quotient
    q = π'∘∙Hom {A = W} {X} N (collapse , refl)
    G = π'Gr N W
    unit = ∣ idfun∙ X ∣₂

    private
      abstract
        ambient : isConnected 2 (typ W)
        ambient = isConnectedCofib 0 {f = a} (isConnectedFunCancel' a (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 1 c))
          (isConnected→isConnectedFun 1 (isConnectedSubtr' N 1 (sphereConnected N))))

        range : 2 + N ≡ suc N + 1
        range = sym (cong (2 +_) (+-suc n 0 ∙ cong suc (+-zero n)))

      module E = FibreConeExcision.Attachment N 2 N range c R.C.quotient
        (inrConnected (suc N) (λ _ → tt) a (isConnected→isConnectedFun (suc N) (sphereConnected N)))
        using (j; kernel)

      abstract
        rotate : (w : typ W) → R.to-suspension (P.inr w) ≡ collapse w
        rotate (P.inl _) = refl
        rotate (P.inr _) = refl
        rotate (P.push _ _) = refl

        kernel : (x : fst G) → isInKer q x → Cubical.Algebra.Group.Morphisms.isInIm i x
        kernel x t = E.kernel x (S.elim
          {B = λ y → isInKer q y → isInKer (π'∘∙Hom N E.j) y}
          (λ _ → isProp→isSet (λ _ _ → funExt λ _ → S.squash₂ _ _ _ _))
          (λ v e → pointed (E.j ∘∙ v) (T.map (λ { (z , s) →
            R.from-suspension z , funExt λ u → sym (R.from-to _)
              ∙ cong R.from-suspension (rotate (fst v u) ∙ funExt⁻ s u) })
            (free ((collapse , refl) ∘∙ v) e))) x t)

    module With (m r : ℕ) (prime : IncidenceDivisor.Residues (suc r))
      (b : S₊ (suc N) → typ W)
      (degree : (p : collapse (b north) ≡ north) → T.∥ Degree N (collapse ∘ b , p) (m · suc r) ∥₁)
      {Y : Pointed₀} (f : W →∙ Y) (attached : Null (fst f ∘ b))
      (F : Pointed₀) (cf : isConnected (2 + N) (typ F)) (period : Period (suc r) N F)
      (g : typ W → typ F) (live : ¬ Null g)
      (zero : (w : S₊ (suc N) → typ W) → Null (g ∘ w)) where
      h = π'∘∙Hom N f
      H = π'Gr N Y

      Bound : Type₀
      Bound = (x : fst G) → T.∥ Σ[ y ∈ fst (π'Gr N B) ]
        fst h (fst i y) ≡ pos m ℤ[ H ]· fst h x ∥₁

      private
        module Factor (s : (x : A) → g (P.inr x) ≡ pt F) (e : g (P.inl tt) ≡ pt F) where
          v : X →∙ F
          fst v north = g (P.inl tt)
          fst v south = pt F
          fst v (merid z i) = (cong g (P.push z) ∙ s (a z)) i
          snd v = e

          d = π'∘∙Hom N v

          abstract
            agree : (w : typ W) → g w ≡ fst v (collapse w)
            agree (P.inl _) = refl
            agree (P.inr x) = s x
            agree (P.push z i) j = compPath-filler (cong g (P.push z)) (s (a z)) j i

            nonzero : ¬ isInKer d unit
            nonzero t = live (T.map (λ { (z , p) →
              z , funExt λ w → agree w ∙ funExt⁻ p (collapse w) }) (free (v ∘∙ idfun∙ X) t))

            test : (x : fst G) → isInKer d (fst q x)
            test = S.elim (λ _ → S.isSetPathImplicit) λ u →
              pointed (v ∘∙ ((collapse , refl) ∘∙ u)) (T.map (λ { (z , p) →
                z , funExt λ w → sym (agree (fst u w)) ∙ funExt⁻ p w }) (zero (fst u)))

          module C = IncidenceDivisor.At.From r prime m (π'-comm n {A = X}) unit q h d (period _) nonzero

          abstract
            descend : (p : b north ≡ pt W) → Bound
            descend p x = T.rec T.squash₁ (λ { (a , k , t) →
              let z = C.normalize ∣ b , p ∣₂ a k t (pointed (f ∘∙ (b , p)) attached)
                  u , l = πₙ'Sⁿ-gen-by-idfun N (fst q x)
                  y , s , e = C.With.reduce-degree z x u l (test x)
              in T.map (λ { (v , t) → v , cong (fst h) t ∙ e }) (kernel y s) })
              (degree (snd ((collapse , refl) ∘∙ (b , p))))

      abstract
        bound : Bound
        bound x = T.rec T.squash₁ (λ s → Tr.rec {n = 1} T.squash₁ (λ e →
          Tr.rec {n = 1} T.squash₁ (λ p → Factor.descend s e p x)
            (fst (isConnectedPath 1 ambient (b north) (pt W))))
          (fst (isConnectedPath 1 (isConnectedSubtr' N 2 cf) (g (P.inl tt)) (pt F))))
          (dim (λ u → g (P.inr u) ≡ pt F) (λ _ → isConnectedPath (suc N) cf _ _))

open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.WordCoordinates using (encode)
open import StemSeven.JamesPowers using (quintic)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MooreJamesGysin using (killed)
open import StemSeven.WordBundle using (Rstage)
open import StemSeven.TorsionTransfer using (Inverse)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
open import CellObstruction using (Null)
open import RelativeMultiple using (Divisible)
open import CircleTenthSquare using (module Twenty; detects)
import StemSeven.CellChain as Cells
import StemSeven.MiddleOrder as Order
import NineIncidence as Nine
import FourteenThirdCircle as Circle

import IncidenceDivisor

G = π'Gr 19 (S₊∙ 3)

private
  module A = BocksteinSquare.At 7 4 using (module B; module On)
  module D = A.On {R} (λ x → quintic (fst encode (fst x))) killed detects
    using (module With; Witness; witnesses)

module On (s : Nine.Model) where
  module J = Circle.On s
  open Nine.Model s using (previous; a₁₇; a₁₈; compare)
  open Model previous using (earlier; a₁₅; a₁₆)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (t; a₈; a₉; a₁₀)
  open Nine.Stages using (attach; read; step; connected)
  B = J.A₉.B
  Y = Susp∙ (Susp B)

  abstract
    dim : Dimension ℓ-zero 18 B
    dim = attach 17 a₁₇ (attach 16 a₁₆ (attach 15 a₁₅ (attach 14 a₁₄ (attach 13 a₁₃
      (attach 12 a₁₂ (attach 11 a₁₁ (attach 10 a₁₀ (attach 9 a₉ (attach 8 a₈ (Cells.On.dim t))))))))))

  private
    module V = SphericalObstruction.At 17 a₁₈ (isConnectedSubtr 3 1 J.A₉.next) dim
      using (module R; module With; B; W)
    module Within (a₁₉ : S₊ 19 → typ V.W)
      (a₂₀ : S₊ 20 → P.cofib a₁₉) (k : P.cofib a₂₀ ≃ Rstage 10)
      (r : P.cofib a₂₀ → S₊ 20) (p : (x : P.cofib a₁₉) → r (P.inr x) ≡ collapse x) where
      module Ten = Order.On 17 a₁₈ dim a₁₉ (attach 18 a₁₈ dim) a₂₀ r p
        (read 10 k) (connected 10 k) 8 Twenty.equivalence Twenty.annihilate using (degree)

      u : typ V.W → R
      u x = read 10 k (P.inr (P.inr x))
      abstract
        conn : isConnectedFun 20 u
        conn = isConnectedComp _ _ 20 (isConnectedFunSubtr 20 2 _ (connected 10 k))
          (isConnectedComp _ _ 20
            (isConnectedFunSubtr 20 1 _ (inrConnected 21 (λ _ → tt) a₂₀
              (isConnected→isConnectedFun 21 (sphereConnected 20))))
            (inrConnected 20 (λ _ → tt) a₁₉ (isConnected→isConnectedFun 20 (sphereConnected 19))))

        attached : Null (u ∘ a₁₉)
        attached = T.∣ read 10 k (P.inr (P.inl tt)) ,
          funExt (λ x → cong (λ z → read 10 k (P.inr z)) (sym (P.push x))) ∣₁

      module L = CircleLiftComparison.At 15 V.R.C.quotient u conn using (module AtMultiple; f)

      module By (y : D.Witness) where
        module Z = D.With y using (restrict; value; vanishes)
        module M = V.With 2 4 IncidenceDivisor.five a₁₉ Ten.degree L.f attached
          A.B.F A.B.conn A.B.period (Z.value ∘ u) (Z.restrict u conn) (λ w → Z.vanishes (u ∘ w))
          using (bound)
        module Lifted = L.AtMultiple 2 M.bound

  abstract
    direct : (p : ℕ) → Inverse p 2 → Divisible p (π'Gr 18 J.Seven.U) → Divisible p G
    direct p inv d x = T.rec T.squash₁ (λ { (a , b , k , r , q) →
      T.rec T.squash₁ (λ y → Tr.rec {n = 1} T.squash₁ (λ e →
        Within.By.Lifted.divide a b k r q y p inv
          (subst (λ z → Divisible p (π'Gr 18 (B , z))) e d) x)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 2 J.A₉.next) (pt J.Seven.U) (pt V.B))))
        D.witnesses }) (step 9 compare)

    suspended : (p : ℕ) → Inverse p 2 → Divisible p (π'Gr 20 Y) → Divisible p G
    suspended p inv d x = T.rec T.squash₁ (λ { (a , b , k , r , q) →
      T.rec T.squash₁ (λ y → Within.By.Lifted.suspended a b k r q y p inv d x)
        D.witnesses }) (step 9 compare)
