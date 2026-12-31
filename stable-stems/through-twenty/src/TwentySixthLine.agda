{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthLine where

-- The boundary of the long fifteenth-stem generator is the
-- full binary kernel of E₆ as soon as the S⁷ estimate is sharp.

import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module BinaryJamesSection where
  -- For a fixed James comparison the dyadic boundary lands
  -- canonically in the sphere. Its values, including the choices
  -- of lifts, are additive. A covering bound transfers as well.

  open import ThreeByThree using (send; Period)
  open import RelativeMultiple using (Killed)

  private module TorsionHomLifts where
    -- A multiplication square gives a canonical lift on a torsion
    -- family whenever the comparison is injective on that torsion.
    open import Cubical.Foundations.Prelude hiding (Lift)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Sigma using (Σ≡Prop)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import MultipleLift using (Divides)
    import TorsionLifts
    open IsGroupHom

    module Along {K X Y : Group₀} (c : Comm X) (i : GroupHom X Y)
      (d : GroupHom K Y) (p : ℕ) (period : Killed p K) (divides : Divides p i) where
      module A = Torsion X c p
      include : GroupHom A.group X
      include = fst , makeIsGroupHom (λ _ _ → refl)
      project = compGroupHom include i

      module At (mono : isMono project) where
        private
          Lift : fst K → Type₀
          Lift k = Σ[ x ∈ fst A.group ] fst project x ≡ fst d k

          abstract
            value : (k : fst K) → Lift k
            value k = T.rec (λ u v → Σ≡Prop (λ _ → GroupStr.is-set (snd Y) _ _)
              (mono {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ { (x , t , r) → (x , t) , r })
              (TorsionLifts.lift i p divides (fst d k) (send {n = p} d k (period k)))

          module A₀ = GroupStr (snd A.group)
          module K₀ = GroupStr (snd K)

        selected : GroupHom K A.group
        fst selected k = fst (value k)
        snd selected = makeIsGroupHom λ k l → mono
          {fst (value (k K₀.· l))} {fst (value k) A₀.· fst (value l)}
          (snd (value (k K₀.· l)) ∙ pres· (snd d) k l
            ∙ cong₂ (GroupStr._·_ (snd Y)) (sym (snd (value k))) (sym (snd (value l)))
            ∙ sym (pres· (snd project) _ _))

        result = compGroupHom selected include

        reads : (k : fst K) → fst i (fst result k) ≡ fst d k
        reads k = snd (value k)

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _^_)
  open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import KernelLabels using (widen)
  open import LoopDetection using (Mod)
  open import LoopHopf using (module Between)
  open import BoundedSuspension using (Bounded)
  import BinaryJamesFamilies

  open IsGroupHom

  module At (X Y : Pointed₀) (h : Between.James X Y) (j : X →∙ π'LES.fib h)
    (tri : (x : typ X) → fst (fst j x) ≡ fst (Between.σ X Y) x)
    (k : ℕ) (c : isConnected 4 (typ (π'LES.fib j))) (high : Mod 2 (π'LES.fib j) (3 + k)) where
    module A = BinaryJamesFamilies.At X Y h j tri k c high
    module J = A.J
    W = π'Gr A.n A.F.fib

    module On (finite : Bounded J.S) {K : Group₀} (r : ℕ) (e : GroupHom K A.B)
      (period : Killed (2 ^ suc r) K) where
      f = compGroupHom e A.d
      module V = TorsionHomLifts.Along.At J.comm A.i f (2 ^ suc r) period
        (A.power r) (J.Count.monic finite (suc r))

      open V public using (reads) renaming (result to δ)

      abstract
        vanishing : (v : fst K) → isInKer A.E (fst δ v)
        vanishing v = J.U.square _ ∙ cong (fst J.A.up) (cong (fst J.U.project) (reads v)
          ∙ A.F.Im-B→fib⊂Ker-fib→A A.n _ T.∣ fst A.V.down (fst e v) , refl ∣₁)
          ∙ pres1 (snd J.A.up)

        cover : ((s : ℕ) (u : fst W) → Period (2 ^ s) W u → isInIm A.d u → isInIm f u) →
          (s : ℕ) (x : fst J.S) → Period (2 ^ s) J.S x → isInKer A.E x → isInIm δ x
        cover all s x t z = T.map (λ { (v , q) → v , cong fst (J.Count.monic finite (suc r + s)
          {x = fst δ v , widen J.S (suc r) (suc r + s) ≤SumLeft _
            (send {n = 2 ^ suc r} δ v (period v))}
          {y = x , widen J.S s (suc r + s) ≤SumRight x t}
          (reads v ∙ q)) }) (all s (fst A.i x) (send {n = 2 ^ s} A.i x t) (J.previous x z))

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.FiniteFamilyBound using (isPropImageBound)
open import StemThree.BoundTransfers using (fin-bound)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period; both)
open import KernelLabels using (restricted)
open import PrimaryVanishing using (Free)
open import ThreeByThree using (Period)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper; Image; module Along)
open import OddSphereFiniteness using () renaming (module Odd to Spheres)
open import TwentySeventhTransfer using (A₆; A₇; E₆; c₆; c₇; Odd; Large; Z; short)
open import TwentySeventhColumn using (module Cup)
open import TwentySixthExact using (finite)
open import SevenRestriction using (encode; u; one; letter)
import BinaryFullKernel
import BinaryShortQuotient

import SelectedJamesPairs
import TwentySeventhCut
import TwentySeventhHopf
open IsGroupHom

private
  module James = SelectedJamesPairs.At.With 4 encode one u letter
  e = TwentySeventhHopf.chart

  base : GroupHom (C 32) Large
  base = (λ x → (x , fzero) , GroupStr.1g (snd Odd)) ,
    makeIsGroupHom (λ _ _ → ≡-× (≡-× refl (sym (GroupStr.·IdR (snd (C 2)) _)))
      (sym (GroupStr.·IdR (snd Odd) _)))
  axis = compGroupHom base (GroupEquiv→GroupHom e)

  abstract
    free : Free 2 Odd
    free x t = sym (snd (inverse 15 2 8 1 refl) Odd x
      (both {C 3} {C 5} 15 (period 2 5) (period 4 3) x))
      ∙ cong (pos 8 ℤ[ Odd ]·_) t ∙ rUnitℤ· Odd _

module On (h : Cup.James) (p : Cup.Agreement encode u h) where
  module D = TwentySeventhColumn.At h p
  module V = TwentySeventhCut.At h p
  module B = V.A.B
  module S = BinaryJamesSection.At (S₊∙ 6) (S₊∙ 12) h D.J.D.j
    (λ _ → refl) 23 (isConnectedSubtr 4 13 D.J.I₀.connected) D.high
  module U = S.On finite 4 axis (period 31 1)

  private
    abstract
      off : isInKer B.d (fst (fst e) short)
      off = T.rec (GroupStr.is-set (snd S.W) _ _) (λ { (v , t) →
        cong (fst B.d) (sym t) ∙ B.vanishes v }) (TwentySeventhHopf.At.short-lifts h p)
    module Q = BinaryShortQuotient.At {C 32} {Odd} (π'-comm 26 {A = S₊∙ 13}) e B.d free off

  abstract
    cover : (s : ℕ) (x : fst A₆) → Period (2 ^ s) A₆ x → isInKer E₆ x → isInIm U.δ x
    cover = U.cover (Q.cover (Spheres.bounded 5 14))

    image : Upper {A₇} 8 c₇ → Image 4 c₆ E₆
    image b r = T.rec (isPropImageBound 4 (fst (restricted c₆ E₆ r))) (λ { (v , t) →
      Along.factor c₆ c₇ E₆ V.H B.J.U.annihilate 1 4 b v t r }) V.family

private
  module Selected = James.Value isSetGroupHom (λ h p → On.U.δ h p)

d : GroupHom (C 32) A₆
d = Selected.value

abstract
  vanishing : (v : fst (C 32)) → isInKer E₆ (fst d v)
  vanishing v = T.rec (GroupStr.is-set (snd A₇) _ _) (λ { (h , p , t) →
    cong (λ j → fst E₆ (fst j v)) t ∙ On.U.vanishing h p v }) Selected.possible

  cover : (s : ℕ) (x : fst A₆) → Period (2 ^ s) A₆ x → isInKer E₆ x → isInIm d x
  cover s x t z = T.rec T.squash₁ (λ { (h , p , q) → T.map
    (λ { (v , w) → v , cong (λ j → fst j v) q ∙ w }) (On.cover h p s x t z) }) Selected.possible

  image : Upper {A₇} 8 c₇ → Image 4 c₆ E₆
  image b r = T.rec (isPropImageBound 4 (fst (restricted c₆ E₆ r))) (λ { (h , p) → On.image h p b r })
    (Cup.extension encode one u letter)

  monic : Lower {A₆} 128 c₆ → Upper {A₇} 8 c₇ → isInjective d
  monic low b = BinaryFullKernel.At.monic c₆ E₆ 3 32 low (image b) d (fin-bound 32) cover
