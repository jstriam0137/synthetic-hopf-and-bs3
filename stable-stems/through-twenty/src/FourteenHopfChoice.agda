{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenHopfChoice where

-- The ν̄-coordinate of H₇ is the stable κ-coordinate on all of
-- π₂₁(S⁷). This comparison gives a section criterion without
-- requiring any particular James map or any unstable chart.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import FourteenthDescent using (Stable)
open import FourteenthOctonion using (A₇; from-seven)
open import FourteenthUpper using (descend-six)
open import FourteenBinaryChoice using (Choice; κ-bit)
open import SevenFibreHopf using (H; James)
open import SevenRestriction using (encode; u; letter) renaming (one to column)
open import SuspensionComposition using (iterate; module Post)
open import EighthClassification using (C₂; Klein; eighth-stem; eighth-stem-at-second)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (η)
import FourteenBinaryChoice as Source
import FourteenStable as Stable14
import FourteenthJamesImage as Image
import JamesCupLift
import EtaSigma
open IsGroupHom

module Character where
  Bit = ℤGroup/ 2
  private
    module B = GroupStr (snd Bit)
  one : (z : Fin 2) → ¬ (z ≡ fzero) → z ≡ fone
  one = ℤ/2-elim {A = λ z → ¬ (z ≡ fzero) → z ≡ fone} (λ p → Empty.rec (p refl)) (λ _ → refl)

  module At {G : Group₀} (f g : GroupHom G Bit)
    (ker : (x : fst G) → isInKer f x → isInKer g x) where
    private
      module A = GroupStr (snd G)
      abstract
        same : (x y : fst G) → fst f x ≡ fst f y → fst g x ≡ fst g y
        same x y p = GroupTheory.·CancelR Bit (B.inv (fst g y))
          (cong (fst g x B.·_) (sym (presinv (snd g) y)) ∙ sym (pres· (snd g) x (A.inv y))
            ∙ ker (x A.· A.inv y) (pres· (snd f) x (A.inv y)
              ∙ cong₂ B._·_ p (presinv (snd f) y) ∙ B.·InvR (fst f y))
            ∙ sym (B.·InvR (fst g y)))

    abstract
      equal : T.∥ Σ[ y ∈ fst G ] ¬ isInKer g y ∥₁ → (x : fst G) → fst g x ≡ fst f x
      equal nz x = ℤ/2-elim {A = λ j → fst f x ≡ j → fst g x ≡ j} (ker x)
        (λ p → T.rec (B.is-set _ _) (λ { (y , t) →
          same x y (p ∙ sym (one (fst f y) (λ q → t (ker y q)))) ∙ one (fst g y) t }) nz)
        (fst f x) refl

module Cup = JamesCupLift.At 4
E² = iterate 20 6 2
top = iterate 18 10 2
by-η = π'∘∙Hom 18 (η 8)
stable-bit = compGroupHom E² κ-bit

private
  module A = GroupStr (snd Stable)
  module B = GroupStr (snd C₂)
  module D = Chart 239 (π'Gr 18 (S₊∙ 12)) (seventh-stem 3)
  e = eighth-stem 1
  i = invGroupEquiv e
  proj : GroupHom Klein C₂
  proj = fst , makeIsGroupHom (λ _ _ → refl)

ν̄-bit = compGroupHom (GroupEquiv→GroupHom i) proj

private
  abstract
    nonzero : T.∥ Σ[ x ∈ fst A₇ ] ¬ isInKer stable-bit x ∥₁
    nonzero = T.map (λ c → fst (Source.From.second c) , Source.From.detected c) Source.exists

    triple : (x : fst Stable) → pos 3 ℤ[ Stable ]· x ≡ x
    triple x = cong (x A.·_) (Stable14.exponent x) ∙ A.·IdR x

    axis : fst by-η ∣ σ 3 ∣₂ ≡ fst (fst e) (fzero , fone)
    axis = sym (Post.natural 17 10 9 (η 7) 1 ∣ σ 2 ∣₂)
      ∙ cong (fst (iterate 17 9 1)) EtaSigma.commute ∙ sym (eighth-stem-at-second 1)

    axis-zero : isInKer (compGroupHom by-η ν̄-bit) D.generator
    axis-zero = cong (fst ν̄-bit) (cong (fst by-η) (seventh-stem-at-one 3) ∙ axis)
      ∙ cong fst (retEq (fst e) (fzero , fone))

    lift : (k : Fin 2) → Σ[ y ∈ π' 19 (S₊∙ 12) ] fst by-η y ≡ fst (fst e) (fzero , k)
    lift = ℤ/2-elim {A = λ k → Σ[ y ∈ π' 19 (S₊∙ 12) ] fst by-η y ≡ fst (fst e) (fzero , k)}
      (1π' 19 , pres1 (snd by-η) ∙ sym (pres1 (snd e))) (∣ σ 3 ∣₂ , axis)

abstract
  factors : (z : π' 19 (S₊∙ 11)) → isInKer ν̄-bit z →
    Σ[ y ∈ π' 19 (S₊∙ 12) ] fst by-η y ≡ z
  factors z q = let y , t = lift (snd (invEq (fst e) z)) in
    y , t ∙ cong (fst (fst e)) (≡-× (sym q) refl) ∙ secEq (fst e) z

  kills : (z : π' 19 (S₊∙ 11)) → isInIm by-η z → isInKer ν̄-bit z
  kills z = T.rec (B.is-set _ _) (λ { (v , t) →
    let k = pos (fst (invEq (fst (seventh-stem 3)) v))
        r = compGroupHom by-η ν̄-bit
    in cong (fst ν̄-bit) (sym t) ∙ cong (fst r) (sym (D.generates v))
      ∙ homPresℤ· r D.generator k ∙ cong (k ℤ[ C₂ ]·_) axis-zero ∙ rUnitℤ· C₂ k })

  suspended : (z : π' 19 (S₊∙ 11)) →
    fst (invEq (fst (eighth-stem 3)) (fst top z)) ≡ fst ν̄-bit z
  suspended z = cong (λ a → fst (invEq (fst (eighth-stem 3)) a))
    (cong (fst top) (sym (secEq (fst e) z)))
    ∙ cong fst (retEq (fst (eighth-stem 3)) (invEq (fst e) z))

  live : (z : π' 19 (S₊∙ 11)) → ¬ isInIm by-η z → ¬ (fst top z ≡ 1π' 21)
  live z nz p = nz T.∣ factors z (sym (suspended z)
    ∙ cong (λ a → fst (invEq (fst (eighth-stem 3)) a)) p
    ∙ cong fst (pres1 (snd (invGroupEquiv (eighth-stem 3))))) ∣₁

module At (h : James) (p : Cup.Agreement encode u h) where
  module J = Image.At h p
  private
    abstract
      vanishes : (x : fst A₇) → isInKer J.read x → isInKer from-seven x
      vanishes x t = T.rec (A.is-set _ _) (λ { (y , s) →
        T.rec (A.is-set _ _) (λ { (w , q) → sym (q ∙ s ∙ triple (fst from-seven x))
          ∙ Stable14.vanishes w }) (descend-six y) }) (J.descend x t)

      ker : (x : fst A₇) → isInKer J.read x → isInKer stable-bit x
      ker x t = cong (λ z → snd (invEq (fst Stable14.chart) z)) (vanishes x t)
        ∙ cong snd (pres1 (snd (invGroupEquiv Stable14.chart)))

  abstract
    character : (x : fst A₇) → fst stable-bit x ≡ J.bit x
    character = Character.At.equal J.read stable-bit ker nonzero

    read : (x : fst A₇) (z : π' 19 (S₊∙ 11)) → fst (H h 19) x ≡ fst top z →
      fst stable-bit x ≡ fst ν̄-bit z
    read x z t = character x ∙ cong (λ a → fst (invEq (fst (eighth-stem 3)) a))
      t ∙ suspended z

    detects : (x : fst A₇) (z : π' 19 (S₊∙ 11)) → fst (H h 19) x ≡ fst top z →
      ¬ isInIm by-η z → ¬ isInKer κ-bit (fst E² x)
    detects x z t nz q = nz T.∣ factors z (sym (read x z t) ∙ q) ∣₁

  choice : (x : fst A₇) (z : π' 19 (S₊∙ 11)) → fst (H h 19) x ≡ fst top z →
    ¬ isInIm by-η z → Choice
  choice x z t nz = fst E² x , detects x z t nz

-- Only a proposition remains after fixing the witness E²x.
choice : (x : fst A₇) (z : π' 19 (S₊∙ 11)) →
  ((h : James) → Cup.Agreement encode u h → fst (H h 19) x ≡ fst top z) →
  ¬ isInIm by-η z → Choice
choice x z t nz = fst E² x , λ q → T.rec Empty.isProp⊥
  (λ { (h , p) → At.detects h p x z (t h p) nz q }) (Cup.extension encode column u letter)
