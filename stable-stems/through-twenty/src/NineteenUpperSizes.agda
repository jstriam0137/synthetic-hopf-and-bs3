{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenUpperSizes where

-- The H₁₄ column removes a factor of two. The Whitehead columns
-- W₁₄ν², W₁₃σ and W₁₂(π₃₁S²³) cost at most 2, 2 and 4.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; _+_; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
import Cubical.Data.Sum as Sum
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.TwoValues using (module Pair)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import EighthClassification using (eighth-stem)
open import StablePrecomposition using (module StableRight)
open import StemSeven.TorsionTransfer using (Comm)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (source-bound; Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.CyclicPower using (module Generated)
open import BoundedSuspension using (Bounded)
open import OddSphereFiniteness using (module Odd)
open import BinaryBounds using (Upper; Image)
open import BinaryDescent using (module Step; from-primary)
open import ThreeByThree using (send; Period)
open import HigherBinary using (module Stem19)
open import NineteenMiddleColumns public using (E₁₃; E₁₄; H₁₄; module Thirteen; module Fourteen)
import NineteenMiddleColumns as Rim
import NineteenRimParity as Parity
import NineteenRimCoordinates as Top
import NineteenSection as Sec
import JamesInvariant
import JamesGap
import CyclicPrimaryLine as Line
import CyclicKernelMultiple as Period
import SquareOrder
open IsGroupHom

A : ℕ → Group₀
A n = π'Gr (18 + n) (S₊∙ n)
c : (n : ℕ) → Comm (A n)
c n = π'-comm (17 + n) {A = S₊∙ n}
S = Stem.G 19 25
s = π'-comm 63 {A = S₊∙ 46}
module R₁₇ = Step (c 17) s Parity.stable using (extend; via)
module R₁₅ = Step (c 15) (c 17) (GroupEquiv→GroupHom Rim.pair) using (via-mono)
module R₁₄ = Step (c 14) (c 15) E₁₄
module R₁₃ = Step (c 13) (c 14) E₁₃ using (detect; extend)
module Twelve = JamesInvariant.James 10 28 (3 , refl) (2 , refl) using (E; H)
module X = JamesGap.At 11 29
module Y = JamesGap.At 10 28
E₁₂ = Twelve.E
H₁₃ = Twelve.H
module R₁₂ = Step (c 12) (c 13) E₁₂
module Sixth = Line.With 0 0 1 (sixth-stem 17) refl
module Seventh = Chart 239 (Stem.G 7 16) (seventh-stem 16)
P₁₄ = Fourteen.Current.attaching
P₁₃ = X.Current.attaching
P₁₂ = Y.Current.attaching
wσ = fst P₁₃ Seventh.generator

private
  e = Sec.sphere 25
  t = Top.thirty-six-seventeen
  f = Parity.stable
  label : Fin 2 → fst (A 17)
  label i = fst (fst t) (i , Top.M.1g)
  by = StableRight.precompose 7 16 (σ 16) (S₊∙ 13)

  abstract
    labels : (x : fst (A 17)) → isInKer f x → T.∥ Σ[ i ∈ Fin 2 ] label i ≡ x ∥₁
    labels x h =
      let i , y = invEq (fst t) x
          p = secEq (fst t) x
          q = sym (retEq (fst e) y) ∙ cong (invEq (fst e))
            (sym (Top.stabilizes (i , y)) ∙ cong (fst f) p ∙ h ∙ sym (pres1 (snd e)))
            ∙ retEq (fst e) Top.M.1g
      in T.∣ i , cong (λ z → fst (fst t) (i , z)) (sym q) ∙ p ∣₁

    mono : isInjective (GroupEquiv→GroupHom Rim.pair)
    mono x h = sym (retEq (fst Rim.pair) x) ∙ cong (invEq (fst Rim.pair))
      (h ∙ sym (pres1 (snd Rim.pair))) ∙ retEq (fst Rim.pair) _

abstract
  period : Period 2 (A 13) wσ
  period = cong (pos 2 ℤ[ A 13 ]·_) (cong (fst P₁₃) (seventh-stem-at-one 16))
    ∙ send {n = 2} by _ (SquareOrder.OddSquare.On.twice 10 72 refl)

axis = Generated.hom (A 13) wσ 1 period
private module D = Pair (A 13) wσ period using (Either; times)

abstract
  line : (x : fst (A 13)) → isInKer E₁₃ x → isInIm axis x
  line x h = T.map (λ { (v , q) →
    let k = fst (invEq (fst (seventh-stem 16)) v)
        u = sym (homPresℤ· P₁₃ Seventh.generator (pos k)) ∙ cong (fst P₁₃) (Seventh.generates v) ∙ q
    in Sum.rec (λ z → fzero , pres1 (snd axis) ∙ sym z)
      (λ z → fone , GroupStr.·IdR (snd (A 13)) wσ ∙ sym z)
      (subst D.Either u (D.times k)) })
    (X.Current.preimage (5 , refl) (4 , refl) x h)

  seventeen : Upper {A 17} 32 (c 17)
  seventeen = R₁₇.extend 16 2 label
    (R₁₇.via 16 (from-primary S s 16 (Stem19.upper 25)))
    (λ _ x _ → labels x) (source-bound label (fin-bound 2))

  fifteen : Upper {A 15} 32 (c 15)
  fifteen = R₁₅.via-mono mono 32 seventeen

  fourteen : Upper {A 14} 64 (c 14)
  fourteen = R₁₄.extend 32 2 (fst P₁₄) (R₁₄.via 32 fifteen)
    (λ _ x _ → Fourteen.Current.preimage (7 , refl) (6 , refl) x)
    (source-bound (fst P₁₄) (Chart.bound 1 (Stem.G 6 19) (sixth-stem 19)))

  bounded₁₄ : Bounded (A 14)
  bounded₁₄ = T.map (λ { (n , h) → _ ,
    Period.extension E₁₃ H₁₄ Thirteen.exact (suc n) 2 h
      (Chart.period 1 _ (sixth-stem 17)) }) (Odd.bounded 5 18)

  image₁₃ : Image 32 (c 13) E₁₃
  image₁₃ = R₁₃.detect H₁₄ Thirteen.suspends Rim.hopf bounded₁₄ 1 32 1 fourteen
    Sixth.family Sixth.member

  thirteen : Upper {A 13} 64 (c 13)
  thirteen = R₁₃.extend 32 2 (fst axis) image₁₃
    (λ _ x _ → line x) (source-bound (fst axis) (fin-bound 2))

  small : Bound 4 (fst (Stem.G 8 13))
  small = equivalence-bound
    (compEquiv (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2}))) (fst (eighth-stem 13))) (fin-bound 4)

  twelve : Upper {A 12} 256 (c 12)
  twelve = R₁₂.extend 64 4 (fst P₁₂) (R₁₂.via 64 thirteen)
    (λ _ x _ → Y.Current.preimage (3 , refl) (2 , refl) x)
    (source-bound (fst P₁₂) small)
