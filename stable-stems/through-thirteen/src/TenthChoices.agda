{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthChoices where

-- The two lower choices play different roles. A second axis on S³
-- supplies the 2-primary classes at S⁵ and S⁶ and the full groups on
-- S⁷ and S⁸. A lift of β₁ across the double suspension supplies the
-- remaining factor of order nine.

module AtSeven where
  -- An arbitrary class of π₁₂(S³) outside the distinguished order-two
  -- subgroup supplies both lower charts. No representative, extension,
  -- coextension or selected nullhomotopy is required.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; idGroupEquiv; makeIsGroupHom)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.CoprimeSplit using (product)
  open import StemThree.CyclicPower using (module Generated)
  open import CyclicStabilization using (combine)
  open import TenthSuspensions using (A; from-nine)
  open import OctonionicSquare using (module Tenth)
  open import SeventhDetection using (B; lifted; two)
  open import TenthUnstable using (μη₉; to-nine; on-candidate; projects)
  open import TenthComplete using (odd; μη)
  open TenthComplete.Lower using (P; Q)
  open import MuClassification using (C₂; K; Candidate; module Charts; exists; with-representative)
  open import NineGeometricKernel using (b)
  import TenthCharts as Charts₁₀
  import TenthCyclic
  import NextTargets
  import BottomNine
  import OddTenth
  open IsGroupHom using (pres·; pres1)

  private
    module N = GroupStr (snd (A 9))
    module V = GroupStr (snd (A 12))
    u v : fst K
    u = (1 , tt) , (0 , tt)
    v = (0 , tt) , (1 , tt)

  module With (x : fst B) (nz : ¬ (x ≡ 1π' 12)) (other : ¬ (x ≡ b)) where
    private
      module Compare (c : Candidate) where
        t = fst (with-representative c)
        e = Charts.twelve-three t
        h = GroupEquiv→GroupHom e
        g = compGroupHom h to-nine

        abstract
          second : fst g v ≡ μη₉
          second = cong (fst to-nine) (snd (with-representative c)) ∙ sym (on-candidate c)

          read : fst to-nine x ≡ μη₉
          read = decide (invEq (fst e) x) (secEq (fst e) x)
            where
            P₀ : fst K → Type₀
            P₀ w = fst h w ≡ x → fst to-nine x ≡ μη₉

            decide : (w : fst K) → P₀ w
            decide (i , j) = ℤ/2-elim {A = λ k → P₀ (k , j)}
              (ℤ/2-elim {A = λ l → P₀ ((0 , tt) , l)}
                (λ q → Empty.rec (nz (sym q ∙ pres1 (snd h))))
                (λ q → cong (fst to-nine) (sym q) ∙ second) j)
              (ℤ/2-elim {A = λ l → P₀ ((1 , tt) , l)}
                (λ q → Empty.rec (other (sym q ∙ Charts.mark t)))
                (λ q → cong (fst to-nine) (sym q) ∙ pres· (snd g) u v
                  ∙ cong₂ N._·_ (cong (fst to-nine) (Charts.mark t) ∙ BottomNine.zero) second
                  ∙ N.·IdL _) j) i

    μη₇ : fst (A 7)
    μη₇ = fst lifted x

    abstract
      double : fst Tenth.double μη₇ ≡ μη₉
      double = T.rec (N.is-set _ _) Compare.read exists

      stable : fst OddTenth.stable μη₇ ≡ μη
      stable = cong (fst from-nine) double ∙ projects

    private
      module M = Generated (A 7) μη₇ 1 (two x)
      include : GroupHom Charts₁₀.Odd (A 7)
      include = fst , makeIsGroupHom (λ _ _ → refl)
      start = combine (π'-comm 15 {A = S₊∙ 7}) M.hom include
      abstract
        lifts : (y : fst Charts₁₀.D) → fst OddTenth.stable (fst start y) ≡ fst (fst Charts₁₀.chart) y
        lifts (i , w) = pres· (snd OddTenth.stable) _ _
          ∙ cong (V._· fst OddTenth.stable (fst w))
            (homPresℤ· OddTenth.stable μη₇ (pos (fst i))
              ∙ cong (pos (fst i) ℤ[ A 12 ]·_) stable)
          ∙ sym (Charts₁₀.formula i w)

    seven : GroupEquiv Charts₁₀.P (A 7)
    seven = TenthCyclic.Seven.Section.chart start Charts₁₀.chart lifts

    seventeen-seven : GroupEquiv P (A 7)
    seventeen-seven = compGroupEquiv (product idGroupEquiv (product idGroupEquiv odd)) seven

    eighteen-eight : GroupEquiv Q (A 8)
    eighteen-eight = compGroupEquiv (product idGroupEquiv seventeen-seven) NextTargets.eighteen-eight

module AtFive where
  -- A choice of the second axis at π₁₂(S³) determines the two-primary
  -- factors at S⁵ and S⁶. For full charts, the additional datum is
  -- equivalent to a class on S⁵ with nonzero multiple by 24.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquiv→GroupHom; compGroupEquiv; invGroupEquiv; idGroupEquiv; makeIsGroupHom)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module At; inverse; eight)
  import StemSeven.CoprimeSplit as CRT
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import TenthSuspensions using (A)
  open import TenthDescent using (to-seven; onto-seven)
  open import TenthCharts using (five-six)
  open import TenthComplete using (module Lower)
  open import JamesOddLower using (period; triple-kernel)
  open import LowerCharts using (Binary)
  open import SeventhDetection using (B)
  open import NineGeometricKernel using (b)
  import NinthTorsion
  open IsGroupHom using (pres1; pres·)

  Full = DirProd Binary (ℤGroup/ 9)
  Live : fst (A 5) → Type₀
  Live t = ¬ (pos 24 ℤ[ A 5 ]· t ≡ 1π' 15)

  private
    module H = GroupStr (snd Binary)
    module Eight = Chart 7 (ℤGroup/ 8) idGroupEquiv
    module Two = Chart 1 (ℤGroup/ 2) idGroupEquiv
    module Three = Chart 2 (ℤGroup/ 3) idGroupEquiv
    module Split = CRT.On (A 5) (π'-comm 13 {A = S₊∙ 5})
    module Parts = Split.Split 8 9 (inverse 8 9 1 1 refl)
    module Map = At (π'-comm 13 {A = S₊∙ 5}) (π'-comm 15 {A = S₊∙ 7}) to-seven 8
    module Transfer = Map.Kernel 3 (inverse 8 3 3 1 refl) triple-kernel

    embed : GroupHom Binary Lower.P
    fst embed (i , j) = i , j , (0 , tt)
    snd embed = makeIsGroupHom (λ _ _ → refl)

    cut : GroupHom Lower.P Binary
    fst cut (i , j , _) = i , j
    snd cut = makeIsGroupHom (λ _ _ → refl)

    odd : GroupHom Lower.P (ℤGroup/ 3)
    odd = (λ x → snd (snd x)) , makeIsGroupHom (λ _ _ → refl)

    abstract
      binary : (x : fst Binary) → pos 8 ℤ[ Binary ]· x ≡ H.1g
      binary (i , j) = ≡-× (homPresℤ· left (i , j) (pos 8) ∙ Eight.period i)
        (homPresℤ· right (i , j) (pos 8) ∙ multiply (ℤGroup/ 2) j 4 2
          ∙ cong (pos 4 ℤ[ ℤGroup/ 2 ]·_) (Two.period j) ∙ rUnitℤ· (ℤGroup/ 2) (pos 4))
        where
        left : GroupHom Binary (ℤGroup/ 8)
        left = fst , makeIsGroupHom (λ _ _ → refl)
        right : GroupHom Binary (ℤGroup/ 2)
        right = snd , makeIsGroupHom (λ _ _ → refl)

      clean : (x : fst Lower.P) → pos 8 ℤ[ Lower.P ]· x ≡ GroupStr.1g (snd Lower.P) →
        fst embed (fst cut x) ≡ x
      clean x p = ≡-× refl (≡-× refl (sym (sym (snd (eight 1) G y (Three.period y))
        ∙ cong (pos (fst (eight 1)) ℤ[ G ]·_) (sym (homPresℤ· odd x (pos 8))
          ∙ cong (fst odd) p ∙ pres1 (snd odd))
        ∙ rUnitℤ· G (pos (fst (eight 1))))))
        where
        G : Group₀
        G = ℤGroup/ 3
        y : fst (ℤGroup/ 3)
        y = fst odd x

      transfer : GroupEquiv Map.X.group Map.Y.group
      transfer = Transfer.Cover.equivalence 1 (inverse 8 1 1 0 refl) λ y →
        T.map (λ { (x , e) → x , e ∙ sym (GroupStr.·IdR (snd (A 7)) _) }) (onto-seven y)

  module FromSeven (e : GroupEquiv Lower.P (A 7)) where
    private
      up = GroupEquiv→GroupHom e
      down = GroupEquiv→GroupHom (invGroupEquiv e)
      f : fst Binary → fst Map.Y.group
      f x = fst up (fst embed x) ,
        sym (homPresℤ· up _ (pos 8)) ∙ cong (fst up)
          (sym (homPresℤ· embed x (pos 8)) ∙ cong (fst embed) (binary x) ∙ pres1 (snd embed))
          ∙ pres1 (snd up)
      g : fst Map.Y.group → fst Binary
      g y = fst cut (fst down (fst y))
      abstract
        chart : GroupEquiv Binary Map.Y.group
        chart = (f , isoToIsEquiv (iso f g
          (λ y → kerGroup≡ Map.Y.scale (cong (fst up) (clean _
            (sym (homPresℤ· down (fst y) (pos 8)) ∙ cong (fst down) (snd y) ∙ pres1 (snd down)))
              ∙ secEq (fst e) (fst y))) (λ x → cong (fst cut) (retEq (fst e) (fst embed x)))))
          , makeIsGroupHom (λ x y → kerGroup≡ Map.Y.scale (cong (fst up) (pres· (snd embed) x y)
            ∙ pres· (snd up) _ _))

    at-two : GroupEquiv Binary Map.X.group
    at-two = compGroupEquiv chart (invGroupEquiv transfer)

    split-five : GroupEquiv (DirProd Binary NinthTorsion.B) (A 5)
    split-five = compGroupEquiv (CRT.product at-two idGroupEquiv)
      (compGroupEquiv Parts.equivalence (Split.full 72 period))

    split-six : GroupEquiv (DirProd Binary NinthTorsion.B) (A 6)
    split-six = compGroupEquiv split-five five-six

    module AtOdd (t : fst (A 5)) (live : Live t) where
      private
        module N = NinthTorsion.Generator (pos 8 ℤ[ A 5 ]· t)
          (sym (multiply (A 5) t 9 8) ∙ period t)
          (λ q → live (multiply (A 5) t 3 8 ∙ q))

      fifteen-five : GroupEquiv Full (A 5)
      fifteen-five = compGroupEquiv (CRT.product idGroupEquiv N.chart) split-five

      sixteen-six : GroupEquiv Full (A 6)
      sixteen-six = compGroupEquiv fifteen-five five-six

  module With (x : fst B) (nz : ¬ (x ≡ 1π' 12)) (other : ¬ (x ≡ b)) =
    FromSeven (AtSeven.With.seventeen-seven x nz other)

  -- Conversely a chart supplies the required class, by reading off
  -- the order-nine axis. A Toda-bracket member is sufficient as well.
  abstract
    necessary : GroupEquiv Full (A 5) → Σ[ t ∈ fst (A 5) ] Live t
    necessary e = fst f v , λ p → snotz (cong (λ w → fst (snd w))
      (sym (retEq (fst e) (pos 24 ℤ[ Full ]· v))
        ∙ cong (invEq (fst e)) (homPresℤ· f v (pos 24) ∙ p ∙ sym (pres1 (snd f)))
        ∙ retEq (fst e) (H.1g , (0 , tt))))
      where
      v : fst Full
      v = H.1g , (1 , tt)
      f : GroupHom Full (A 5)
      f = GroupEquiv→GroupHom e

    bracket : (t : fst (A 5)) → Lower.Member t → Live t
    bracket t p q = Lower.order-nine t p (sym (snd (eight 4) (A 5) y nine)
      ∙ cong (pos (fst (eight 4)) ℤ[ A 5 ]·_) (sym (multiply (A 5) t 8 3) ∙ q)
      ∙ rUnitℤ· (A 5) _)
      where
      y : fst (A 5)
      y = pos 3 ℤ[ A 5 ]· t
      nine : pos 9 ℤ[ A 5 ]· y ≡ 1π' 15
      nine = sym (homPresℤ· (Split.L.scale 3) t (pos 9))
        ∙ cong (fst (Split.L.scale 3)) (Lower.nine-times t p) ∙ pres1 (snd (Split.L.scale 3))

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import SeventhDetection using (B)
open import NineGeometricKernel using (b)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven)
import BetaSeven
import TenthBetaFibre

open AtFive public using (Full; Live; module FromSeven; necessary; bracket)

module With (x : fst B) (nz : ¬ (x ≡ 1π' 12)) (other : ¬ (x ≡ b)) where
  open AtSeven.With x nz other public
  open AtFive.With x nz other public

  module OverBeta (t : fst (A 5)) (p : fst to-seven t ≡ BetaSeven.β₁) =
    AtOdd t (bracket t (transport (sym (TenthBetaFibre.fibre t)) p))
