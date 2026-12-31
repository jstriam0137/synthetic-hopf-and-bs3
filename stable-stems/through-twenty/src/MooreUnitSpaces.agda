{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnitSpaces where

-- The two-cell sequence of the binary Moore space and its suspensions.
-- By using the same space throughout we retain the geometric double.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedCofiber using (module Adjunction; module Additivity; module Exactness)
open import Puppe using (Maps)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; unit; weaken; sphere; pushout; suspension)
import MooreUnitPair as P
open Adjunction
open IsGroupHom
open ST using (∣_∣₂)

module Classes (k : ℕ) (X Y : Pointed₀) where
  e = adj k {X} {Y}
  a = ST.setTruncIso e
  high = Iso.fun a
  low = Iso.inv a
  abstract
    send-zero : high ∣ const∙ X (loops k Y) ∣₂ ≡ ∣ const∙ (up k X) Y ∣₂
    send-zero = cong ∣_∣₂ (up-zero k {X} {Y})
    pull-zero : low ∣ const∙ (up k X) Y ∣₂ ≡ ∣ const∙ X (loops k Y) ∣₂
    pull-zero = cong low (sym send-zero) ∙ Iso.ret a _

private k = 7
module Spheres (n : ℕ) (Y : Pointed₀) where
  open Classes k (S₊∙ (suc n)) Y public
  E = Additivity.raise k n Y
  abstract
    formula : (x : π' (suc n) (loops k Y)) → high x ≡ fst E x
    formula = ST.elim (λ _ → ST.isSetPathImplicit) λ g → refl

    scales : (m : ℕ) (x : π' (suc n) (loops k Y)) →
      high (pos m ℤ[ π'Gr n (loops k Y) ]· x) ≡ pos m ℤ[ π'Gr (k + n) Y ]· high x
    scales m x = formula _ ∙ homPresℤ· E x (pos m)
      ∙ cong (pos m ℤ[ π'Gr (k + n) Y ]·_) (sym (formula x))

    restricts : (m : ℕ) (x : π' (suc (k + n)) Y) →
      low (pos m ℤ[ π'Gr (k + n) Y ]· x) ≡ pos m ℤ[ π'Gr n (loops k Y) ]· low x
    restricts m x = cong low (cong (pos m ℤ[ π'Gr (k + n) Y ]·_) (sym (Iso.sec a x))
      ∙ sym (scales m (low x))) ∙ Iso.ret a _

M : ℕ → Pointed₀
M k = up k P.M
i : (k : ℕ) → up k (S₊∙ 11) →∙ M k
i k = up∙ k P.bottom
q : (k : ℕ) → M k →∙ up k (S₊∙ 12)
q k = up∙ k P.top

private
  un : (j : ℕ) → Dimension ℓ-zero j Unit
  un zero = unit
  un (suc j) = weaken (un j)
abstract
  dim : (k : ℕ) → Dimension ℓ-zero (k + 12) (typ (M k))
  dim zero = pushout 11 (λ _ → tt) (fst P.degree) (sphere 11) (un 12) (weaken (sphere 11))
  dim (suc k) = suspension (k + 12) (dim k)

module On (Y : Pointed₀) where
  module A = Spheres 10 Y
  module B = Spheres 11 Y
  module C = Classes k P.M Y
  module U = P.Base.Into (loops k Y)
  low = π'Gr (k + 10) Y
  high = π'Gr (k + 11) Y
  image : Maps (M k) Y → fst low
  image = ST.map (_∘∙ i k)
  collapse : fst high → Maps (M k) Y
  collapse = ST.map (_∘∙ q k)

  abstract
    restrict : (f : Maps P.M (loops k Y)) → A.high (U.image f) ≡ image (C.high f)
    restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (natural k {P.Base.S} {P.M} {Y} g P.bottom)

    project : (f : fst U.high) → C.high (U.B.collapse f) ≡ collapse (B.high f)
    project = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (natural k {P.M} {S₊∙ 12} {Y} g P.top)

    extend : (x : fst low) → pos 2 ℤ[ low ]· x ≡ 1π' (suc (k + 10)) →
      T.∥ Σ[ f ∈ Maps (M k) Y ] image f ≡ x ∥₁
    extend x e = T.map (λ { (v , t) → C.high v ,
      sym (restrict v) ∙ cong A.high t ∙ Iso.sec A.a x }) (U.extend (A.low x)
        (sym (A.restricts 2 x) ∙ cong A.low e ∙ A.pull-zero))

    obstruction : (f : Maps (M k) Y) → pos 2 ℤ[ low ]· image f ≡ 1π' (suc (k + 10))
    obstruction f = let t = restrict (C.low f) ∙ cong image (Iso.sec C.a f) in
      cong (pos 2 ℤ[ low ]·_) (sym t) ∙ sym (A.scales 2 _)
      ∙ cong A.high (U.obstruction _ T.∣ C.low f , refl ∣₁) ∙ A.send-zero

    divisible : (x : fst high) → collapse x ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ Σ[ v ∈ fst high ] pos 2 ℤ[ high ]· v ≡ x ∥₁
    divisible x e = T.map (λ { (v , t) → B.high v ,
      sym (B.scales 2 v) ∙ cong B.high t ∙ Iso.sec B.a x })
      (U.divisible (B.low x) (sym (Iso.ret C.a _) ∙ cong C.low
        (project (B.low x) ∙ cong collapse (Iso.sec B.a x) ∙ e) ∙ C.pull-zero))

    killed : (x : fst high) → (v : fst high) → pos 2 ℤ[ high ]· v ≡ x → collapse x ≡ ∣ const∙ _ _ ∣₂
    killed x v e = sym (cong collapse (Iso.sec B.a x)) ∙ sym (project (B.low x))
      ∙ cong C.high (U.killed (B.low x) T.∣ B.low v , sym (B.restricts 2 v) ∙ cong B.low e ∣₁)
      ∙ C.send-zero

module IntoLoop (Y : Pointed₀) where
  open On (Ω Y)
  private
    Z = loops 7 Y
    abstract
      factor-low : (f : Maps P.M (Ω Z)) → U.image f ≡ 1π' 11 →
        T.∥ Σ[ x ∈ fst U.high ] U.B.collapse x ≡ f ∥₁
      factor-low = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ g e →
        T.map (λ { (v , t) → ∣ v ∣₂ , t }) (Exactness.Factor.through-top P.degree g e)

  abstract
    factor : (f : Maps (M 7) (Ω Y)) → image f ≡ 1π' 18 → T.∥ Σ[ x ∈ fst high ] collapse x ≡ f ∥₁
    factor f r = T.map (λ { (x , t) → B.high x ,
      sym (project x) ∙ cong C.high t ∙ Iso.sec C.a f })
      (factor-low (C.low f) (sym (Iso.ret A.a _) ∙ cong A.low
        (restrict (C.low f) ∙ cong image (Iso.sec C.a f) ∙ r) ∙ A.pull-zero))
