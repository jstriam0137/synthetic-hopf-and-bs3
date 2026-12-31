{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFifthKernel where

-- The bottom attaching class E(qη₇) kills every double suspension
-- on the tenth diagonal. The remaining coset is represented by σ₉ν₁₆.

open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.Cyclic120 using (module Chart)

private module FifthBoundarySweep where
  -- The bottom James boundary sweeps out the fifth suspension kernel
  -- by postcomposition, since π₂₁(S¹¹) is doubly suspended.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Equiv using (invEq; isEquiv)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; bot□)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import SevenFibreHopf using (module Adj)
  open import FibreCohomology using (fibre; down)
  open import SixFibreDetection using (All; detect)
  import StemSeven.EtaPre as Pre
  import SixRestriction as R
  import OddJames as O
  import SuspensionColumns as Columns
  import SixColumns
  import SixClassification
  import SixJames
  import SixFibre
  open IsGroupHom

  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import ThreeByThree using (Period)
  import StemSeven.TorsionTransfer as TT
  import TenthSuspensions as Ten
  import SixFourthFibre
  import DoubleSuspensionBoundary
  open import Cubical.Algebra.Group.Morphisms using (isMono)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)

  X = S₊∙ 5
  A = π'Gr 18 X
  E₅ = suspMapπ'Hom {A = X} 18

  private
    twice = compGroupHom Ten.E₉ Ten.E₁₀

    module At (h : SixJames.James) (p : SixJames.Agreement h) where
      open SixFourthFibre.On h p using (module D; module F; module G; module Range; lift)
      module B = DoubleSuspensionBoundary.On {X = S₊∙ 11} h
      τ = fst (Adj.adj X 18)
      include = G.A→B 18
      project = F.fib→A 18
      u = S.∣ idfun∙ (S₊∙ 11) ∣₂
      abstract
        acyclic : All G.fib 19
        acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 19
          (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
            U 20 (Range.C.embedding U 21 (Range.through U ,
              Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
                (Range.Dom.away U 4 0 3 refl))))) (pt F.fib)

        high : isContr (π' 19 G.fib)
        high = detect 18 G.fib (isConnectedSubtr 3 6 D.second) acyclic

        square : (x : fst A) → fst E₅ x ≡ Iso.fun τ (fst project (fst include x))
        square = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong S.∣_∣₂ (bot□ {A = X} 18 f)
          ∙ cong (Iso.fun τ) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

        mono : isMono include
        mono = isInjective→isMono include λ x e → T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 18)) (isContr→isProp high v (1π' 19))
          ∙ pres1 (snd (G.fib→A 18)) }) (G.Ker-A→B⊂Im-fib→A 18 x e)

        point : (v : π' 9 X) → fst (G.A→B 8) v ≡ fst (B.δ 8) u →
          (z : fst (Ten.A 9)) → fst include (S.rec S.squash₂ (λ f → fst (π'∘∙Hom 18 f) z) v) ≡
            fst (B.δ 18) (fst twice z)
        point = S.elim (λ _ → isProp→isSet (isPropΠ (λ _ → isPropΠ λ _ → S.squash₂ _ _))) λ v t →
          S.elim (λ _ → S.isSetPathImplicit) λ f →
            cong S.∣_∣₂ (sym (∘∙-assoc D.j v f))
            ∙ cong (S.map (_∘∙ f)) t ∙ sym (B.natural f u)
            ∙ cong (fst (B.δ 18)) (cong S.∣_∣₂ (∘∙-idˡ (suspMap 19 (suspMap 18 f))))

        kernel : (x : fst A) → isInKer E₅ x →
          T.∥ Σ[ v ∈ (S₊∙ 9 →∙ X) ] isInIm (π'∘∙Hom 18 v) x ∥₁
        kernel x t = T.rec T.squash₁ (λ { (v , r) → for-v v r }) (lift (fst (B.δ 8) u))
          where
          boundary : isInIm (B.δ 18) (fst include x)
          boundary = B.exact 18 (fst include x)
            (sym (Iso.ret τ _) ∙ cong (Iso.inv τ) (sym (square x) ∙ t)
              ∙ pres1 (snd (Adj.down X 18)))

          for-v : (v : π' 9 X) → fst (G.A→B 8) v ≡ fst (B.δ 8) u →
            T.∥ Σ[ w ∈ (S₊∙ 9 →∙ X) ] isInIm (π'∘∙Hom 18 w) x ∥₁
          for-v = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ v r →
            T.∣ v , T.rec T.squash₁ (λ { (w , q) → T.map
              (λ { (z , s) → z , mono (point S.∣ v ∣₂ r z ∙ cong (fst (B.δ 18)) s ∙ q) })
              (compSurjective Ten.E₉ Ten.E₁₀ Ten.onto-nine Ten.onto-ten w) }) boundary ∣₁

  abstract
    kernel : (x : fst A) → isInKer E₅ x →
      T.∥ Σ[ v ∈ (S₊∙ 9 →∙ X) ] isInIm (π'∘∙Hom 18 v) x ∥₁
    kernel x e = T.rec T.squash₁ (λ { (h , p) → At.kernel h p x e }) SixJames.extension

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import LowProducts using (η)
open import ThreeByThree using (send; Period)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.FourthStem using (q)
open import UnstableClient using (nine-five; first-at-one)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import FourteenOddDouble using (A₅; E₄; E₅)
open import FourteenFifthComplete using (image-four)
open import OctonionicSquare using (module Tenth)
import FourteenFifthKernelMark as Mark
module Sweep = FifthBoundarySweep
import FifthFirstParity as Parity
import TenthDescent as D
import TenthSuspensions as Ten
import NineSquareEta as N
import HigherStems.EtaPrimary as Eta
import StemSeven.EtaPre as Pre
import InvolutionRoots as R
open IsGroupHom
open S using (∣_∣₂)
open Sum using (_⊎_; inl; inr)

w = suspMap 7 (q ∘∙ η 4)
post = π'∘∙Hom 18 w
z = fst post N.σν

private
  module A = GroupStr (snd A₅)
  module B = GroupStr (snd (Ten.A 9))
  module Low = Chart 1 _ nine-five
  U = π'Gr 16 (S₊∙ 6)
  E = suspMapπ'Hom {A = S₊∙ 6} 16
  top = compGroupHom E (π'∘∙Hom 17 q)
  rise = compGroupHom top E₄
  e₆ = compGroupHom D.E₆ (π'∘∙Hom 16 (η 3))
  Twice = R.transfer (All.seventeen-six complete)
    (R.pair (R.cyclic 1 3 refl) (R.cyclic 126 503 refl))

  abstract
    mark : Low.generator ≡ ∣ w ∣₂
    mark = cong (fst (suspMapπ'Hom {A = S₊∙ 4} 7))
      (cong (fst (π'∘∙Hom 7 q)) (first-at-one 4))

    order : (y : fst (Ten.A 6)) → Period 2 U (fst e₆ y)
    order = S.elim (λ _ → S.isSetPathImplicit) λ g →
      send {n = 2} (Pre.With.At.by g (S₊∙ 6)) ∣ η 3 ∣₂ (Eta.two-η 3)

    compare : (y : fst (Ten.A 6)) →
      fst post (fst Tenth.double (fst D.E₆ y)) ≡ fst rise (fst e₆ y)
    compare = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong ∣_∣₂ (sym (suspend-composite-at 7 17 (q ∘∙ η 4) (suspMap 16 (suspMap 15 g)))
        ∙ cong (suspMap 17) (∘∙-assoc q (η 4) (suspMap 16 (suspMap 15 g))
          ∙ cong (q ∘∙_) (sym (suspend-composite-at 6 16 (η 3) (suspMap 15 g)))))

    kill : (y : fst (Ten.A 6)) → isInKer post (fst Tenth.double (fst D.E₆ y))
    kill y = compare y ∙ cong (fst rise) (sym (snd a)) ∙ homPresℤ· rise (fst a) (pos 2)
      ∙ image-four (fst top (fst a))
      where
      a : Σ[ v ∈ fst U ] pos 2 ℤ[ U ]· v ≡ fst e₆ y
      a = Twice (fst e₆ y) (order y)

    low : (x : fst (Ten.A 7)) → isInKer post (fst Tenth.double x)
    low x = T.rec (S.squash₂ _ _) (λ { (y , t) →
      cong (fst (compGroupHom Tenth.double post)) (sym t) ∙ kill y }) (D.onto-six x)

  Cases : fst A₅ → Type₀
  Cases x = (x ≡ A.1g) ⊎ (x ≡ z)

  abstract
    value : (x : fst (Ten.A 9)) → T.∥ Cases (fst post x) ∥₁
    value x = T.rec {A = Σ[ v ∈ fst N.Cosets.P ] N.Cosets.join v ≡ x} T.squash₁ (λ { ((i , y , p) , t) → T.map
      (λ { (v , r) → subst Cases (sym (A.·IdR (fst post (N.Cosets.side i)))
        ∙ cong (fst post (N.Cosets.side i) A.·_) (sym (cong (fst post) (sym r) ∙ low v))
        ∙ sym (pres· (snd post) (N.Cosets.side i) y) ∙ cong (fst post) t) (side i) }) p })
      (N.covers x)
      where
      side : (i : fst (ℤGroup/ 2)) → Cases (fst post (N.Cosets.side i))
      side = ℤ/2-elim {A = λ i → Cases (fst post (N.Cosets.side i))}
        (inl (pres1 (snd post))) (inr refl)

    choose-class : (v : S₊∙ 9 →∙ S₊∙ 5) → (∣ v ∣₂ ≡ 1π' 9) ⊎ (∣ v ∣₂ ≡ ∣ w ∣₂)
    choose-class v = ℤ/2-elim
      {A = λ i → fst (fst nine-five) i ≡ ∣ v ∣₂ → (∣ v ∣₂ ≡ 1π' 9) ⊎ (∣ v ∣₂ ≡ ∣ w ∣₂)}
      (λ t → inl (sym t ∙ pres1 (snd nine-five))) (λ t → inr (sym t ∙ mark))
      (invEq (fst nine-five) ∣ v ∣₂) (secEq (fst nine-five) ∣ v ∣₂)

    post-all : (v : S₊∙ 9 →∙ S₊∙ 5) (x : fst (Ten.A 9)) → T.∥ Cases (fst (π'∘∙Hom 18 v) x) ∥₁
    post-all v = S.elim (λ _ → isProp→isSet T.squash₁) λ f → by f (choose-class v)
      where
      by : (f : S₊∙ 19 →∙ S₊∙ 9) → (∣ v ∣₂ ≡ 1π' 9) ⊎ (∣ v ∣₂ ≡ ∣ w ∣₂) →
        T.∥ Cases ∣ v ∘∙ f ∣₂ ∥₁
      by f (inl p) = T.∣ inl (cong (S.map (_∘∙ f)) p
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)) ∣₁
      by f (inr p) = T.map (subst Cases (cong (S.map (_∘∙ f)) (sym p))) (value ∣ f ∣₂)

abstract
  kernel : (x : fst A₅) → isInKer E₅ x → T.∥ (x ≡ 1π' 19) ⊎ (x ≡ z) ∥₁
  kernel x e = T.rec T.squash₁ (λ { (v , p) → from v p }) (Sweep.kernel x e)
    where
    from : (v : S₊∙ 9 →∙ S₊∙ 5) → isInIm (π'∘∙Hom 18 v) x → T.∥ Cases x ∥₁
    from v = T.rec T.squash₁ (λ { (a , t) → subst (λ u → T.∥ Cases u ∥₁) t (post-all v a) })
