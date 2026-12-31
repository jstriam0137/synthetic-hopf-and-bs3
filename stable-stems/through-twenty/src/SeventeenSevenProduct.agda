{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSevenProduct where

-- A specified element of π₂₄(S⁷) whose η multiple survives
-- stabilization. The choice uses the ordered basis on S⁷.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module FiniteProductTest where
  -- A product with a large image cannot vanish on a subgroup
  -- of small index. The test only needs a bound on the loss from
  -- the source, which can be measured by an auxiliary homomorphism.
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Data.Nat.Order using (_<_)
  open import Cubical.Data.Fin.Base using (Fin; any?)
  open import Cubical.Data.Fin.Properties using (pigeonhole)
  open import Cubical.Relation.Nullary using (¬_; Dec; yes; no; Discrete)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import FiniteKernelLift using (Family)
  import FullFiniteImage
  import KernelLabels
  import CosetFamilies as F
  open IsGroupHom

  module At {G H B K : Group₀} (f : GroupHom G H) (q : GroupHom G B) (p : GroupHom H K)
    (detect : (x : fst G) → isInKer q x → isInKer f x → x ≡ GroupStr.1g (snd G))
    (m n r l : ℕ) (more : m · n < l) (source : Family l (fst G))
    (loss : Bound m (fst B)) (size : Bound (suc r · n) (fst H))
    (products : F.Family (suc r) p) where
    private
      pair : GroupHom G (DirProd B H)
      pair = (λ x → fst q x , fst f x) ,
        makeIsGroupHom (λ x y i → pres· (snd q) x y i , pres· (snd f) x y i)
      mono : isMono pair
      mono = isInjective→isMono pair (λ x e → detect x (cong fst e) (cong snd e))
      values : Family (suc r) (fst K)
      values = (λ i → fst p (fst products i)) , snd products
      kernel : Bound n (Ker p)
      kernel = KernelLabels.bound p r n size values (λ i → T.∣ fst products i , refl ∣₁)
      Zero : Fin l → Type₀
      Zero i = isInKer p (fst f (fst source i))

      abstract
        impossible : ((i : Fin l) → Zero i) → Empty.⊥
        impossible vanish = T.rec Empty.isProp⊥ (λ { (v , t) →
          let i , j , diff , e = pigeonhole more v
          in diff (snd source {i} {j} (mono {fst source i} {fst source j}
            (cong (λ a → fst a , fst (snd a)) (t i j e)))) })
          (FullFiniteImage.product loss kernel l
            (λ i → fst q (fst source i) , fst f (fst source i) , vanish i))

    module Decide (d : Discrete (fst K)) where
      private
        decide : (i : Fin l) → Dec (Zero i)
        decide i = d _ _
        test : (i : Fin l) → Dec (¬ Zero i)
        test i with decide i
        ... | yes t = no (λ h → h t)
        ... | no h = yes h
        force : (i : Fin l) → ¬ (¬ Zero i) → Zero i
        force i h with decide i
        ... | yes t = t
        ... | no t = Empty.rec (h t)
      abstract
        witness : Σ[ x ∈ fst G ] ¬ isInKer p (fst f x)
        witness with any? {n = l} {P = λ i → ¬ Zero i} test
        ... | yes (i , t) = fst source i , t
        ... | no h = Empty.rec (impossible (λ i → force i (λ a → h (i , a))))

private module SeventeenEtaImage where
  -- The two marked η products form a plane. Their lifts in
  -- stem seventeen are specified.
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Data.Sigma using (discreteΣ)
  open import Cubical.Relation.Nullary using (¬_; Discrete; EquivPresDiscrete)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import KappaNuSphere using (Y)
  open import NuStarPrimary using (A; module P)
  open import EighteenEtaReading using (by-eta)
  open import EtaStarSecondProduct using (η*η²; nonzero; separate)
  open import SeventeenMarked using (η*η; filtration-nine)
  open import BinaryFlagChart using (Bit)
  import BinaryFlagChart
  import EighteenBinarySection as Section
  import EighteenMarked as M
  import SeventeenExponent
  import CosetFamilies as F
  open IsGroupHom

  p : GroupHom Y A
  p = compGroupHom by-eta P.binary
  private
    module L = BinaryFlagChart.Over {Y} (π'-comm 61 {A = S₊∙ 46}) SeventeenExponent.twice
    line = L.line filtration-nine
    q = compGroupHom line p
    abstract
      live : ¬ isInKer q fone
      live t = fst (snd (snd (snd M.independent))) (sym Section.identification ∙ t)

      outside : (i : fst Bit) → ¬ (η*η² ≡ fst q i)
      outside = ℤ/2-elim {A = λ i → ¬ (η*η² ≡ fst q i)}
        (λ e → nonzero (e ∙ pres1 (snd q))) separate

  four : F.Family 4 p
  four = F.Extend.double p line η*η outside 2 (F.Pair.two q fone live)

  decide : Discrete (fst A)
  decide = EquivPresDiscrete (fst M.chart) (discreteΣ discreteFin (λ _ → discreteFin))

private module SeventeenSevenRange where
  -- The parity of the first octonionic coordinate vanishes after
  -- double suspension. It detects the kernel on S⁹, and all later
  -- suspensions restrict to injections on the image from S⁷.
  open import Cubical.Foundations.Equiv using (compEquiv; idEquiv; invEquiv)
  open import Cubical.Data.Sum as Sum using ()
  open import Cubical.Data.Fin using (fzero≠fone; factorEquiv)
  open import Cubical.Data.Sigma using (≃-×)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π')
  open import SeventeenSeven using (twenty-four-seven; coordinate; module At)
  open import SeventeenEighthPassage using (A₇; E₇; E²)
  open import SeventeenEightKernel using (off)
  open import SeventeenNineReading using (module Read; residue; bit; detects)
  open import SeventeenNineKernel using (E₉)
  open import SeventeenNineLine using (cases)
  open import SuspensionComposition using (iterate)
  open import FiniteKernelLift using (Family; chart)
  import TwelveNuSquare
  import SeventeenTen
  import SeventeenTwelve
  import SeventeenDescent
  open IsGroupHom

  source : Family 16 (fst A₇)
  source = chart 2 8 (compEquiv
    (≃-× (idEquiv _) (compEquiv (invEquiv (factorEquiv {2} {4}))
      (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))))
    (fst twenty-four-seven))

  to-stable = iterate 23 6 12

  abstract
    through-nine : (x : fst A₇) → isInKer E₉ (fst E² x) → isInKer E² x
    through-nine x t = T.rec (ST.squash₂ _ _) (Sum.rec (λ e → e) (λ e →
      Empty.rec (fzero≠fone (sym vanishes ∙ cong (fst bit) e ∙ detects)))) (cases _ t)
      where
      vanishes : isInKer bit (fst E² x)
      vanishes = Read.triangle (fst E₇ x) ∙ cong (fst residue) (off x) ∙ pres1 (snd residue)

    detect : (x : fst A₇) → isInKer coordinate x → isInKer to-stable x → x ≡ 1π' 24
    detect x t p = At.K.cancel x t (through-nine x
      (SeventeenTen.injective _ (SeventeenTwelve.injective _
        (TwelveNuSquare.injective _ (SeventeenDescent.lower _ (SeventeenDescent.injective _ p))))))

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import StemThree.BoundTransfers using (fin-bound)
open import StableStems.Range using (module Stem)
open SeventeenSevenRange using (source; to-stable; detect)
open import SeventeenEighthPassage using (A₇)
open import SeventeenSeven using (coordinate)
open SeventeenEtaImage using (p; four; decide)
open import SeventeenUpper using (bound)

e = Stem.stabilize 17 27
f = compGroupHom to-stable (GroupEquiv→GroupHom e)

private
  abstract
    reads : (x : fst A₇) → isInKer coordinate x → isInKer f x → x ≡ 1π' 24
    reads x t h = detect x t (sym (retEq (fst e) _) ∙ cong (invEq (fst e))
      (h ∙ sym (IsGroupHom.pres1 (snd e))) ∙ retEq (fst e) _)
  module Search = FiniteProductTest.At.Decide f coordinate p reads
    2 4 3 16 (7 , refl) source (fin-bound 2) bound four decide

point : fst A₇
point = fst Search.witness
live : ¬ isInKer p (fst f point)
live = snd Search.witness
