{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularBarFaces where

-- On literal normalized squarefree words the rectangular coface matrix
-- is the bar-face transpose. The two unit insertions vanish, each
-- internal split uses exactly the actual partial exterior mask product,
-- and every unchanged slot tests its literal word coordinate.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (false≢true; isSetBool; and-zeroʳ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorNormalizedFaces as Faces
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Indices
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorTensorBasis as ExteriorRing
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as Exterior
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flatten
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.RectangularCofaceLayouts as Layouts
import HopfInvariantOne.Algebra.RectangularCofaceMatrix as Matrix

private
  bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext false false f h = refl
  bool-ext false true f h = Empty.rec (false≢true (h refl))
  bool-ext true false f h = Empty.rec (false≢true (f refl))
  bool-ext true true f h = refl

module Construction (g b : ℕ) where
  private
    size = g · b
    module F = Faces.Construction size
    module P = Flatten.Rectangle g b
    module C = Matrix.Matrix g b
    module W = Words.Construction g b
    module E = Exterior.Actual size
    module B (q : ℕ) = Dual.Construction.At size q
    module K (q : ℕ) = Coordinates.Canonical (F.N.Word q) (Indices.Construction.normal-discrete size q) AC.Scalars

  headEqual : Product.Nonempty size → Product.Nonempty size → Bool
  headEqual a d = C.C.equalRows (P.unpack (a .fst)) (P.unpack (d .fst))

  head-equal : (a d : Product.Nonempty size) → headEqual a d ≡ Exterior.equal size (a .fst) (d .fst)
  head-equal a d = bool-ext _ _ forward backward
    where
    forward : headEqual a d ≡ true → Exterior.equal size (a .fst) (d .fst) ≡ true
    forward p = cong (Exterior.equal size (a .fst))
      (sym (sym (P.pack-unpack (a .fst)) ∙ cong P.pack (C.C.equalRows-sound _ _ p) ∙ P.pack-unpack (d .fst)))
      ∙ Exterior.equal-self size (a .fst)
    backward : Exterior.equal size (a .fst) (d .fst) ≡ true → headEqual a d ≡ true
    backward p = cong (λ m → C.C.equalRows (P.unpack (a .fst)) (P.unpack m)) (sym (Exterior.equal-sound size _ _ p))
      ∙ C.C.equalRows-self (P.unpack (a .fst))

  equalWord : (q : ℕ) → F.N.Word q → F.N.Word q → Bool
  equalWord q v w = C.equal q (W.At.rows q v) (W.At.rows q w)

  coordinate : (q : ℕ) (v w : F.N.Word q)
    → B.coefficient q v (B.basis q w .fst true) ≡ equalWord q v w
  coordinate q v w = cases (Indices.Construction.normal-discrete size q w v)
    where
    cases : Dec (w ≡ v) → B.coefficient q v (B.basis q w .fst true) ≡ equalWord q v w
    cases (yes p) = cong (λ t → B.coefficient q t (B.basis q w .fst true)) (sym p)
      ∙ K.basis-diagonal q w true ∙ sym (cong (λ t → equalWord q t w) (sym p) ∙ C.equal-self q (W.At.rows q w))
    cases (no different) = K.basis-off-diagonal q w v different true ∙ sym (absent (equalWord q v w) refl)
      where
      absent : (v′ : Bool) → equalWord q v w ≡ v′ → v′ ≡ false
      absent false eq = refl
      absent true eq = Empty.rec (different (sym (W.At.encode-injective q v w
        (cong (W.At.R.encode q) (C.equal-sound q (W.At.rows q v) (W.At.rows q w) eq)))))

  maybeWord : (q : ℕ) → Maybe (F.N.Word q) → F.N.Word q → Bool
  maybeWord q nothing w = false
  maybeWord q (just v) w = equalWord q v w

  maybe-coordinate : (q : ℕ) (v : Maybe (F.N.Word q)) (w : F.N.Word q)
    → Dual.Construction.maybeCoefficient size q v (B.basis q w .fst true) ≡ maybeWord q v w
  maybe-coordinate q nothing w = refl
  maybe-coordinate q (just v) w = coordinate q v w

  private
    maskPart : (a d z : Product.Nonempty size) → Bool
    maskPart a d z = Exterior.partition size (a .fst) (d .fst) (z .fst)

    maybeHead : Maybe (Product.Nonempty size) → Product.Nonempty size → Bool
    maybeHead nothing z = false
    maybeHead (just a) z = headEqual a z

    combine : (a d z : Product.Nonempty size) → maskPart a d z ≡ maybeHead (F.combine a d) z
    combine a d z = sym (E.multiplication-matrix (a .fst) (d .fst) (z .fst))
      ∙ cong (E.coefficient (z .fst) .fst) (F.combine-value a d) ∙ compare (F.combine a d)
      where
      compare : (m : Maybe (Product.Nonempty size)) → E.coefficient (z .fst) .fst (F.coefficient m) ≡ maybeHead m z
      compare nothing = IsGroupHom.pres1 (E.coefficient (z .fst) .snd)
      compare (just c) = E.on-monomial (z .fst) (c .fst) ∙ sym (head-equal c z)

    attach : (q : ℕ) (m : Maybe (Product.Nonempty size)) (v : F.N.Word q) (z : Product.Nonempty size) (w : F.N.Word q)
      → maybeHead m z and equalWord q v w ≡ maybeWord (suc q) (F.attach q m v) (z , w)
    attach q nothing v z w = refl
    attach q (just a) v z w = refl

    prefix : (q : ℕ) (a z : Product.Nonempty size) (m : Maybe (F.N.Word q)) (w : F.N.Word q)
      → headEqual a z and maybeWord q m w ≡ maybeWord (suc q) (F.prefix q a m) (z , w)
    prefix q a z nothing w = and-zeroʳ (headEqual a z)
    prefix q a z (just v) w = refl

    nonempty-vs-empty : (a : Product.Nonempty size) → C.C.equalRows (P.unpack (a .fst)) C.L.emptyRow ≡ false
    nonempty-vs-empty a = cases (C.C.equalRows (P.unpack (a .fst)) C.L.emptyRow) refl
      where
      cases : (v : Bool) → C.C.equalRows (P.unpack (a .fst)) C.L.emptyRow ≡ v → v ≡ false
      cases false p = refl
      cases true p = Empty.rec (false≢true (sym (a .snd)
        ∙ cong (Product.isEmpty size) (sym (P.pack-unpack (a .fst))
          ∙ cong P.pack (C.C.equalRows-sound _ _ p) ∙ P.pack-empty)
        ∙ Flatten.empty-isEmpty size))

  unit-zero : (q : ℕ) (w : F.N.Word q) (v : F.N.Word (suc q))
    → C.value Layouts.insert (W.At.rows q w) (W.At.rows (suc q) v) ≡ false
  unit-zero q w (a , v) = cong (_and equalWord q v w) (nonempty-vs-empty a)

  later-face : (q : ℕ) (i : Fin.Fin (suc q)) (w : F.N.Word q) (v : F.N.Word (suc q))
    → C.value (Layouts.layout q (Fin.suc i)) (W.At.rows q w) (W.At.rows (suc q) v)
      ≡ maybeWord q (F.tailFace q i v) w
  later-face zero Fin.zero tt v = unit-zero zero tt v
  later-face (suc q) Fin.zero (z , w) (a , d , v) =
    cong (_and equalWord q v w)
      ((λ k → Exterior.partition size (P.pack-unpack (a .fst) k) (P.pack-unpack (d .fst) k) (P.pack-unpack (z .fst) k))
        ∙ combine a d z) ∙ attach q (F.combine a d) v z w
  later-face (suc q) (Fin.suc i) (z , w) (a , v) =
    cong (headEqual a z and_) (later-face q i w v) ∙ prefix q a z (F.tailFace q i v) w
