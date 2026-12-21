{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenParity where

-- Compare the two proposed binary obstructions without assuming
-- nonvanishing. On the cyclic kernel in degree seventeen, suspension
-- three times and precomposition with ν₁₇ both read the same parity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν; ν²; ν·ν)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import TenthSuspensions using (A; E₉)
open import TenthDetection using (module Whitehead)
open import ThirteenSeven using (A₇; two)
open import ThirteenBinary using (νσν; δν²; literal; bottom)
open import ThreeByThree using (Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import OctonionicSquare using (δ; module Tenth)
open import OddTenth using (stable)
open import StemSeven.Projection using (D₇)
import StemSeven.EtaPre as Pre
import NineSquareEta as N
import TenthCyclic as K
import TenthKernels
import NullHopf as H
import MarkedNullHopf as M
open ST using (∣_∣₂)
open IsGroupHom

E³ = iterate 16 6 3
pre = Pre.With.At.by (ν 11) (S₊∙ 7)
νσ = ∣ ν 2 ∘∙ σ 1 ∣₂
ν₁₀σ = ∣ ν 5 ∘∙ σ 4 ∣₂
Wη = TenthKernels.K₁₀.u

private
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd (A 10))
  a = Tenth.X.bottom
  g = pos 3 ℤ[ A 7 ]· a
  w = pos 6 ℤ[ A 10 ]· H.s₁₀

  opaque
    pre-a : fst pre a ≡ δν²
    pre-a = step δ
      where
      step : (d : fst D₇) → fst pre (ST.map (_∘∙ ν 9) d) ≡ ST.map (_∘∙ Stem.suspend 6 ν² 6) d
      step = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (∘∙-assoc f (ν 9) (ν 12)) ∙ cong (ST.map (f ∘∙_)) (ν·ν 6)

    pre-g : fst pre g ≡ δν²
    pre-g = homPresℤ· pre a (pos 3) ∙ cong (pos 3 ℤ[ A₇ ]·_) pre-a
      ∙ cong (δν² X.·_) (two δν² bottom) ∙ X.·IdR δν²

    E-g : fst E³ g ≡ w
    E-g = homPresℤ· E³ a (pos 3) ∙ cong (pos 3 ℤ[ A 10 ]·_)
      (cong (fst E₉) (sym N.carry) ∙ homPresℤ· E₉ H.s₉ (pos 2))
      ∙ sym (multiply (A 10) H.s₁₀ 3 2)

    period : Period 2 (A 10) w
    period = sym (multiply (A 10) H.s₁₀ 2 6) ∙ sym (homPresℤ· E₉ H.s₉ (pos 12)) ∙ M.Whitehead.first

  Pair : fst (A 10) → fst A₇ → Type₀
  Pair x y = ((x ≡ Y.1g) × (y ≡ X.1g)) ⊎ ((x ≡ w) × (y ≡ δν²))

  opaque
    next : (x : fst (A 10)) (y : fst A₇) → Pair x y → Pair (w Y.· x) (δν² X.· y)
    next x y (inl (p , q)) = inr (cong (w Y.·_) p ∙ Y.·IdR w , cong (δν² X.·_) q ∙ X.·IdR δν²)
    next x y (inr (p , q)) = inl (cong (w Y.·_) (p ∙ sym (Y.·IdR w)) ∙ period ,
      cong (δν² X.·_) (q ∙ sym (X.·IdR δν²)) ∙ two δν² bottom)

    scale : (n : ℕ) → Pair (pos n ℤ[ A 10 ]· w) (pos n ℤ[ A₇ ]· δν²)
    scale zero = inl (refl , refl)
    scale (suc n) = next (pos n ℤ[ A 10 ]· w) (pos n ℤ[ A₇ ]· δν²) (scale n)

    align : (x : fst (A 7)) → isInKer stable x → Pair (fst E³ x) (fst pre x)
    align x p = let e = fst K.Seven.kernel
                    i = invEq e (x , p)
                    n = fst i
                    t = cong fst (secEq e (x , p)) in
      subst2 Pair (sym (cong (pos n ℤ[ A 10 ]·_) E-g) ∙ sym (homPresℤ· E³ g (pos n)) ∙ cong (fst E³) t)
        (sym (cong (pos n ℤ[ A₇ ]·_) pre-g) ∙ sym (homPresℤ· pre g (pos n)) ∙ cong (fst pre) t)
        (scale n)

    composite : Pair ν₁₀σ νσν
    composite = subst2 Pair (Post.natural 16 9 6 (ν 2) 3 ∣ σ 1 ∣₂)
      (cong ∣_∣₂ (∘∙-assoc (ν 2) (σ 1) (ν 12)) ∙ sym literal)
      (align νσ (Post.natural 16 9 6 (ν 2) 5 ∣ σ 1 ∣₂ ∙ H.other-order M.full))

opaque
  split : ((ν₁₀σ ≡ Y.1g) × (νσν ≡ X.1g)) ⊎ ((ν₁₀σ ≡ Wη) × (νσν ≡ δν²))
  split = subst (λ u → ((ν₁₀σ ≡ Y.1g) × (νσν ≡ X.1g)) ⊎ ((ν₁₀σ ≡ u) × (νσν ≡ δν²)))
    Whitehead.ten composite

  from-whitehead : ¬ (ν₁₀σ ≡ Y.1g) → νσν ≡ δν²
  from-whitehead nz = choose split
    where
    choose : ((ν₁₀σ ≡ Y.1g) × (νσν ≡ X.1g)) ⊎ ((ν₁₀σ ≡ Wη) × (νσν ≡ δν²)) → νσν ≡ δν²
    choose (inl (p , _)) = Empty.rec (nz p)
    choose (inr (_ , q)) = q

  from-zero : ν₁₀σ ≡ Y.1g → νσν ≡ X.1g
  from-zero z = choose split
    where
    choose : ((ν₁₀σ ≡ Y.1g) × (νσν ≡ X.1g)) ⊎ ((ν₁₀σ ≡ Wη) × (νσν ≡ δν²)) → νσν ≡ X.1g
    choose (inl (_ , q)) = q
    choose (inr (p , _)) = Empty.rec (Whitehead.ten-nonzero (sym p ∙ z))
