{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TenSource where

private
  module WordInduction where
    open import HopfInvariantOne.Geometry.StableWordInduction public

private
  module FourCoordinates where
    -- In degree 29, restriction to the four axes already determines a class.
    -- Use the binary product theorem at three nodes of a balanced product.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import HopfInvariantOne.Geometry.ProductCohomologyRange
      using (Product∙; left-inclusion; right-inclusion; module Binary)
    open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
    import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
    import HopfInvariantOne.Geometry.FiniteEMTower as EM
    import StemSeven.HighObservationExpressions as W
    import StemSeven.HighFirstStage as First

    Y = EM.EMProduct W.first
    coordinate : (j : Fin 4) → Y →∙ EM∙ ℤ/2 (First.degree j)
    coordinate j = (λ a → a j) , refl

    private
      H : Pointed₀ → Type₀
      H A = coHomRed 29 ℤ/2 A
      module Law (A : Pointed₀) = AbGroupStr (snd (coHomRedGr 29 ℤ/2 A))
      module F = Exact.Functor ℤ/2 29
      pull : {A B : Pointed₀} → A →∙ B → H B → H A
      pull = coHomFun∙ 29
      conn : Pointed₀ → Type₀
      conn A = isConnected 21 (typ A)

      module Split (A B : Pointed₀) (ca : conn A) (cb : conn B) where
        Z = Product∙ A B
        connected : conn Z
        connected = connected-sigma 21 ca (λ _ → cb)
        module K = Binary ℤ/2 29 A B 19 19 ca cb (9 , refl)
        module U = Law A
        module V = Law B
        module T = Law Z
        i = left-inclusion A B
        j = right-inclusion A B
        p : Z →∙ A
        p = fst , refl
        q : Z →∙ B
        q = snd , refl
        ax : H Z → H A
        ax = pull i
        bx : H Z → H B
        bx = pull j

        abstract
          split : (x : H Z) → pull p (ax x) T.+ pull q (bx x) ≡ x
          split x = sym (retEq (fst K.equivalence) w)
            ∙ cong (invEq (fst K.equivalence)) (ΣPathP (left , right))
            ∙ retEq (fst K.equivalence) x
            where
            w : H Z
            w = pull p (ax x) T.+ pull q (bx x)
            left : ax w ≡ ax x
            left = IsGroupHom.pres· (snd (coHomHom∙ {G = ℤ/2} 29 i)) _ _
              ∙ cong₂ U._+_
                 (F.compose i p (ax x) ∙ F.homotopy (p ∘∙ i) (idfun∙ A) (λ _ → refl) (ax x)
                  ∙ F.identity A (ax x))
                 (F.compose i q (bx x) ∙ F.homotopy (q ∘∙ i) (const∙ A B) (λ _ → refl) (bx x)
                  ∙ F.constant A B (bx x))
              ∙ U.+IdR _
            right : bx w ≡ bx x
            right = IsGroupHom.pres· (snd (coHomHom∙ {G = ℤ/2} 29 j)) _ _
              ∙ cong₂ V._+_
                 (F.compose j p (ax x) ∙ F.homotopy (p ∘∙ j) (const∙ B A) (λ _ → refl) (ax x)
                  ∙ F.constant B A (ax x))
                 (F.compose j q (bx x) ∙ F.homotopy (q ∘∙ j) (idfun∙ B) (λ _ → refl) (bx x)
                  ∙ F.identity B (bx x))
              ∙ V.+IdL _

        pair : Y →∙ A → Y →∙ B → Y →∙ Z
        pair f g = (λ y → fst f y , fst g y) , ΣPathP (snd f , snd g)

        abstract
          along : (P : H Y → Type₀)
            → ({x y : H Y} → P x → P y → P (Law._+_ Y x y))
            → (f : Y →∙ A) (g : Y →∙ B)
            → ((x : H A) → P (pull f x)) → ((x : H B) → P (pull g x))
            → (z : H Z) → P (pull (pair f g) z)
          along P plus f g l r z = subst P (sym factor) (plus (l (ax z)) (r (bx z)))
            where
            factor : pull (pair f g) z ≡ Law._+_ Y (pull f (ax z)) (pull g (bx z))
            factor = cong (pull (pair f g)) (sym (split z))
              ∙ IsGroupHom.pres· (snd (coHomHom∙ {G = ℤ/2} 29 (pair f g))) _ _
              ∙ cong₂ (Law._+_ Y)
                (F.compose (pair f g) p (ax z) ∙ F.homotopy (p ∘∙ pair f g) f (λ _ → refl) (ax z))
                (F.compose (pair f g) q (bx z) ∙ F.homotopy (q ∘∙ pair f g) g (λ _ → refl) (bx z))

      a b c d : Fin 4
      a = 0 , tt
      b = 1 , tt
      c = 2 , tt
      d = 3 , tt
      module L = Split (EM∙ ℤ/2 20) (EM∙ ℤ/2 21)
        (isConnectedEM 20) (isConnectedSubtr 21 1 (isConnectedEM 21))
      module R = Split (EM∙ ℤ/2 23) (EM∙ ℤ/2 27)
        (isConnectedSubtr 21 3 (isConnectedEM 23)) (isConnectedSubtr 21 7 (isConnectedEM 27))
      module Both = Split L.Z R.Z L.connected R.connected
      lo = L.pair (coordinate a) (coordinate b)
      hi = R.pair (coordinate c) (coordinate d)
      pack = Both.pair lo hi
      unpack : Both.Z →∙ Y
      fst unpack t (0 , tt) = fst (fst t)
      fst unpack t (1 , tt) = snd (fst t)
      fst unpack t (2 , tt) = fst (snd t)
      fst unpack t (3 , tt) = snd (snd t)
      snd unpack = funExt λ where
        (0 , tt) → refl
        (1 , tt) → refl
        (2 , tt) → refl
        (3 , tt) → refl

      abstract
        retract : (x : H Y) → pull pack (pull unpack x) ≡ x
        retract x = F.compose pack unpack x ∙ F.homotopy (unpack ∘∙ pack) (idfun∙ Y) pointwise x
          ∙ F.identity Y x
          where
          pointwise : (v : typ Y) → fst unpack (fst pack v) ≡ v
          pointwise v = funExt λ where
            (0 , tt) → refl
            (1 , tt) → refl
            (2 , tt) → refl
            (3 , tt) → refl

    abstract
      span : (P : coHomRed 29 ℤ/2 Y → Type₀)
        → ({x y : coHomRed 29 ℤ/2 Y} → P x → P y → P (AbGroupStr._+_ (snd (coHomRedGr 29 ℤ/2 Y)) x y))
        → ((j : Fin 4) (u : coHomRed 29 ℤ/2 (EM∙ ℤ/2 (First.degree j))) → P (coHomFun∙ 29 (coordinate j) u))
        → (x : coHomRed 29 ℤ/2 Y) → P x
      span P plus cols x = subst P (retract x)
        (Both.along P plus lo hi
          (L.along P plus (coordinate a) (coordinate b) (cols a) (cols b))
          (R.along P plus (coordinate c) (coordinate d) (cols c) (cols d))
          (pull unpack x))

-- H̃²⁹ of the first observation layer is spanned by the admissible
-- operations on the four coordinates. The connectivity bounds here
-- exclude products and identify the layer comparison with pullback.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Data.Nat using (ℕ; _+_; suc)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import StemSeven.HighFirstStage as First

import StemSeven.TenTools as Tools

private
  module Along (k d : ℕ) (small : d < suc k) (X : Pointed₀) (f : X →∙ EM∙ ℤ/2 (suc k)) where
    n = suc k
    K = EM∙ ℤ/2 n
    t = n + d
    G = coHomRedGr t ℤ/2 X
    H = coHomRedGr t ℤ/2 K
    module A = AbGroupStr (G .snd)
    pull = coHomHom∙ {G = ℤ/2} t f
    generator : coHomRed n ℤ/2 X
    generator = ST.∣ f ∣₂
    module B = WordInduction.At k d small using (fundamental; span)
    module T = Tools.Along f n B.fundamental
    abstract
      span : (P : G .fst → Type₀) → ((x : G .fst) → isProp (P x)) → P A.0g
        → ({x y : G .fst} → P x → P y → P (x A.+ y))
        → ((w : Words.Word) (p : Words.degree w ≡ d) → Words.Admissible w →
           P (subst (λ l → coHomRed l ℤ/2 X) (refl {x = t}) (Red.At.Data.word X n w generator d p)))
        → (x : H .fst) → P (pull .fst x)
      span P prop zero add basis = B.span (λ x → P (pull .fst x)) (λ _ → prop _)
        (subst P (sym (IsGroupHom.pres1 (pull .snd))) zero)
        (λ {x} {y} a b → subst P (sym (IsGroupHom.pres· (pull .snd) x y)) (add a b))
        (λ w p admissible → subst P (substRefl _
          ∙ sym (T.natural w d p ∙ cong (λ x → Red.At.Data.word X n w x d p)
            (cong ST.∣_∣₂ (∘∙-idʳ f)))) (basis w p admissible))

  bound : (j : Fin 4) → 20 ≤ First.degree j
  bound (0 , tt) = 0 , refl
  bound (1 , tt) = 1 , refl
  bound (2 , tt) = 3 , refl
  bound (3 , tt) = 7 , refl
  simple : (j : Fin 4) → 2 ≤ First.degree j
  simple (0 , tt) = 18 , refl
  simple (1 , tt) = 19 , refl
  simple (2 , tt) = 21 , refl
  simple (3 , tt) = 25 , refl

module At (r : First.Stage.R.RealizationData) where
  private
    module I = First.I using (observations)
    module F = First.Stage.R.Chosen r using (module C; module S; observations; layer-generator)
    module Range = Conn.StageConnectivity.Range F.observations 19 19
      (Conn.StageConnectivity.next-connected I.observations 20
        (isConnectedSubtr 20 1 (sphereConnected 20)) (λ _ → 0 , refl)) bound bound simple
      using (layer-cohomology-equivalence)
    X = F.C.Cofiber
    H = coHomRedGr 29 ℤ/2 X
    module A = AbGroupStr (H .snd)
    compare = Range.layer-cohomology-equivalence ℤ/2 29 (9 , refl)
    f = F.S.layer-evaluation
    proj : (j : Fin 4) → X →∙ EM∙ ℤ/2 (First.degree j)
    proj j = FourCoordinates.coordinate j ∘∙ f

  Generators : (H .fst → Type₀) → Type₀
  Generators P = (j : Fin 4) (d : ℕ) (eq : First.degree j + d ≡ 29)
    (w : Words.Word) (p : Words.degree w ≡ d) → Words.Admissible w →
    P (subst (λ n → coHomRed n ℤ/2 X) eq (Red.At.Data.word X (First.degree j) w (F.layer-generator j) d p))

  abstract
    span : (P : H .fst → Type₀) → ((x : H .fst) → isProp (P x))
      → P A.0g → ({x y : H .fst} → P x → P y → P (x A.+ y))
      → Generators P → (x : H .fst) → P x
    span P prop zero add basis x = subst P (secEq (compare .fst) x)
      (FourCoordinates.span (λ u → P (coHomFun∙ 29 f u))
        (λ {u} {v} a b → subst P (sym (IsGroupHom.pres· (compare .snd) u v)) (add a b))
        (λ j y → subst P (sym (Exact.Functor.compose ℤ/2 29 f (FourCoordinates.coordinate j) y))
          (coordinate j y)) (invEq (compare .fst) x))
      where
      coordinate : (j : Fin 4) (y : coHomRed 29 ℤ/2 (EM∙ ℤ/2 (First.degree j))) → P (coHomFun∙ 29 (proj j) y)
      coordinate j@(0 , tt) = Along.span 19 9 (10 , refl) X (proj j) P prop zero add (basis j 9 refl)
      coordinate j@(1 , tt) = Along.span 20 8 (12 , refl) X (proj j) P prop zero add (basis j 8 refl)
      coordinate j@(2 , tt) = Along.span 22 6 (16 , refl) X (proj j) P prop zero add (basis j 6 refl)
      coordinate j@(3 , tt) = Along.span 26 2 (24 , refl) X (proj j) P prop zero add (basis j 2 refl)
