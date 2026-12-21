{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaAxes where

-- Degree 35 lies below every mixed product of the five factors.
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
open import KappaResolution using (e)

first : EM.EMCoordinates
first .EM.EMCoordinates.count = 5
first .EM.EMCoordinates.degree = e

Y = EM.EMProduct first
coordinate : (j : Fin 5) → Y →∙ EM∙ ℤ/2 (e j)
coordinate j = (λ a → a j) , refl

private
  H : Pointed₀ → Type₀
  H A = coHomRed 35 ℤ/2 A
  module Law (A : Pointed₀) = AbGroupStr (snd (coHomRedGr 35 ℤ/2 A))
  module F = Exact.Functor ℤ/2 35
  pull : {A B : Pointed₀} → A →∙ B → H B → H A
  pull = coHomFun∙ 35
  conn : Pointed₀ → Type₀
  conn A = isConnected 20 (typ A)

  module Split (A B : Pointed₀) (ca : conn A) (cb : conn B) where
    Z = Product∙ A B
    connected : conn Z
    connected = connected-sigma 20 ca (λ _ → cb)
    module K = Binary ℤ/2 35 A B 18 18 ca cb (1 , refl)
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
        left = IsGroupHom.pres· (snd (coHomHom∙ {G = ℤ/2} 35 i)) _ _
          ∙ cong₂ U._+_
             (F.compose i p (ax x) ∙ F.homotopy (p ∘∙ i) (idfun∙ A) (λ _ → refl) (ax x)
              ∙ F.identity A (ax x))
             (F.compose i q (bx x) ∙ F.homotopy (q ∘∙ i) (const∙ A B) (λ _ → refl) (bx x)
              ∙ F.constant A B (bx x))
          ∙ U.+IdR _
        right : bx w ≡ bx x
        right = IsGroupHom.pres· (snd (coHomHom∙ {G = ℤ/2} 35 j)) _ _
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
          ∙ IsGroupHom.pres· (snd (coHomHom∙ {G = ℤ/2} 35 (pair f g))) _ _
          ∙ cong₂ (Law._+_ Y)
            (F.compose (pair f g) p (ax z) ∙ F.homotopy (p ∘∙ pair f g) f (λ _ → refl) (ax z))
            (F.compose (pair f g) q (bx z) ∙ F.homotopy (q ∘∙ pair f g) g (λ _ → refl) (bx z))


  a b c d h : Fin 5
  a = 0 , tt
  b = 1 , tt
  c = 2 , tt
  d = 3 , tt
  h = 4 , tt
  module L = Split (EM∙ ℤ/2 19) (EM∙ ℤ/2 21)
    (isConnectedEM 19) (isConnectedSubtr 20 2 (isConnectedEM 21))
  module R = Split (EM∙ ℤ/2 22) (EM∙ ℤ/2 24)
    (isConnectedSubtr 20 3 (isConnectedEM 22)) (isConnectedSubtr 20 5 (isConnectedEM 24))
  module B = Split L.Z R.Z L.connected R.connected
  module M = Split B.Z (EM∙ ℤ/2 26) B.connected (isConnectedSubtr 20 7 (isConnectedEM 26))
  lo = L.pair (coordinate a) (coordinate b)
  hi = R.pair (coordinate c) (coordinate d)
  pack = M.pair (B.pair lo hi) (coordinate h)
  unpack : M.Z →∙ Y
  fst unpack (t , u) (0 , tt) = fst (fst t)
  fst unpack (t , u) (1 , tt) = snd (fst t)
  fst unpack (t , u) (2 , tt) = fst (snd t)
  fst unpack (t , u) (3 , tt) = snd (snd t)
  fst unpack (t , u) (4 , tt) = u
  snd unpack = funExt λ where
    (0 , tt) → refl
    (1 , tt) → refl
    (2 , tt) → refl
    (3 , tt) → refl
    (4 , tt) → refl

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
        (4 , tt) → refl

abstract
  span : (P : H Y → Type₀)
    → ({x y : H Y} → P x → P y → P (Law._+_ Y x y))
    → ((j : Fin 5) (u : H (EM∙ ℤ/2 (e j))) → P (pull (coordinate j) u))
    → (x : H Y) → P x
  span P plus cols x = subst P (retract x)
    (M.along P plus (B.pair lo hi) (coordinate h)
      (B.along P plus lo hi
        (L.along P plus (coordinate a) (coordinate b) (cols a) (cols b))
        (R.along P plus (coordinate c) (coordinate d) (cols c) (cols d))) (cols h)
      (pull unpack x))
