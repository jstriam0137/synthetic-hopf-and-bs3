{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineCP3 where

-- A section of loops over CP⁴ gives a fibrewise map on the
-- twice-suspended tautological circle over CP³. At the marked fibre
-- the two-coordinate inclusion is homotopic to the bottom cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; rUnit; lUnit)
open import Cubical.Foundations.Path using (symIso; compPath→Square)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (pos; _·_; ·IdR)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Degree using (degree; degreeIdfun)
open import Cubical.HITs.Susp using (Susp; suspFun; merid; north; south; congSuspEquiv; toSusp)
import Cubical.HITs.Join as Jn
open import DiagonalTorus using (T; Line; o)
open import StemSeven.ProjectiveExtension using (module CP; circle; line; basis; L)
import StemSeven.ProjectiveExtension as E
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.ProjectiveFour using (bottom; Result)
open import LineChart using (module A; line-chart)
open import LineRead using (raw; raw-degree)
open import CrossPower using (power)
open import JoinSlots using (Q')

private
  tip : (n : ℕ) {x : T} (p : Line x) →
    Path (CP.HP (suc n)) (x , Jn.inr p) (o , Jn.inr refl)
  tip n p i = p (~ i) , Jn.inr (λ j → p (~ i ∧ j))

  cell : (n : ℕ) (x : T) (u : CP.coordinates n x) → Susp (Line x) → CP.HP (suc n)
  cell n x u north = x , Jn.inl u
  cell n x u south = o , Jn.inr refl
  cell n x u (merid p i) = ((λ j → x , Jn.push u p j) ∙ tip n p) i

  low : (x : T) → Line x → CP.coordinates 3 x
  low x a = Jn.inl (Jn.inl (Jn.inl a))

  last : CP.HP 1 → CP.HP 4
  last (x , z) = x , Jn.join→ (low x) (idfun _) z

  abstract
    cone : {X Y : Type₀} {u v : X} (r : u ≡ v) (p : Y) →
      Square (Jn.push u p) (cong Jn.inl r) refl (sym (Jn.push v p))
    cone {u = u} r p = J (λ v r → Square (Jn.push u p) (cong Jn.inl r) refl (sym (Jn.push v p)))
      (compPath→Square (sym (rUnit refl) ∙ sym (rCancel (Jn.push u p)))) r

    moved : (z : CP.HP 1) → last z ≡ bottom z
    moved (x , Jn.inl a) = refl
    moved (x , Jn.inr p) i = x , Jn.push (Jn.inl (Jn.inl (Jn.inr p))) p (~ i)
    moved (x , Jn.push a p i) j = x , cone (λ k → Jn.inl (Jn.inl (Jn.push a p k))) p j i

    cell-eq : (z : Susp (Line o)) →
      last (cell 0 o refl z) ≡ cell 3 o (CP.coordinate-point 3) z
    cell-eq north = refl
    cell-eq south = refl
    cell-eq (merid p i) j = cong-∙ last (λ k → o , Jn.push refl p k) (tip 0 p) j i

    label : (x : T) (p q : Line x) →
      fst (CP.total-coordinates 0) ((x , q) , p) ≡ q ∙ sym p
    label x p = J (λ x p → (q : Line x) →
      fst (CP.total-coordinates 0) ((x , q) , p) ≡ q ∙ sym p)
      (λ q → transportRefl q ∙ rUnit q) p

    invert : (z : Susp (Line o)) → A.collapse (cell 0 o refl z) ≡ suspFun sym z
    invert north = refl
    invert south = refl
    invert (merid p i) j = (cong-∙ A.collapse (λ k → o , Jn.push refl p k) (tip 0 p)
      ∙ sym (rUnit _) ∙ cong merid (label o p refl ∙ sym (lUnit _))) j i

    reorder : (z : Susp (Line o)) →
      cell 3 o (CP.coordinate-point 3) z ≡ bottom (cell 0 o refl z)
    reorder z = sym (cell-eq z) ∙ moved (cell 0 o refl z)

    relate : (n : ℕ) (x : L) → E.power n x ≡ power n x
    relate zero x = refl
    relate (suc n) x = cong (x ∙_) (relate n x)

  reversed : Line o ≃ S₊ 1
  reversed = compEquiv (isoToEquiv symIso) circle
  one : Susp (Line o) ≃ S₊ 2
  one = congSuspEquiv reversed

  abstract
    on-line : (z : Susp (Line o)) → fst line (cell 0 o refl z) ≡ fst one z
    on-line z = cong (suspFun (fst circle)) (line-chart _ ∙ invert z) ∙ fuse z
      where
      fuse : (u : Susp (Line o)) → suspFun (fst circle) (suspFun sym u) ≡ fst one u
      fuse north = refl
      fuse south = refl
      fuse (merid p i) = refl

    read : (w : Result) (z : S₊ 2) → fst w (cell 3 o (CP.coordinate-point 3) (invEq one z))
      ≡ power 1344 (toSusp (S₊∙ 2) z)
    read w z = cong (fst w) (reorder a) ∙ snd w b ∙ power-times 56 24 (basis b)
      ∙ relate 1344 (basis b)
      ∙ cong (power 1344 ∘ toSusp (S₊∙ 2)) (on-line a ∙ secEq one z)
      where
      a : Susp (Line o)
      a = invEq one z
      b : CP.HP 1
      b = cell 0 o refl a

chart : Q' 2 (Line o) ≃ S₊ 3
chart = congSuspEquiv one

Family : Type₀
Family = (z : CP.HP 3) → Q' 2 (Line (fst z)) → S₊ 3

module Build (w : Result) where
  φ : Family
  φ (x , u) = raw (S₊∙ 3) (fst w ∘ cell 3 x u)

  marked : S₊ 3 → S₊ 3
  marked = φ (pt (CP.HP∙ 3)) ∘ invEq chart

  abstract
    value : degree 3 marked ≡ pos 1344
    value = cong (degree 3) (funExt natural ∙ cong (raw (S₊∙ 3)) (funExt (read w)))
      ∙ raw-degree 1 1344 (idfun _) ∙ cong (pos 1344 ·_) (degreeIdfun 2) ∙ ·IdR _
      where
      natural : (z : S₊ 3) → marked z ≡
        raw (S₊∙ 3) (fst w ∘ cell 3 o (CP.coordinate-point 3) ∘ invEq one) z
      natural north = refl
      natural south = refl
      natural (merid z i) = refl
