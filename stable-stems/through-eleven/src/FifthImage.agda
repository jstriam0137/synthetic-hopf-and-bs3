{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthImage where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.PrimaryAssembly using (small-five)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using (projection)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import SevenFibreHopf using (module Adj)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SixRestriction using (V)
import StemSeven.EtaPre as Pre
import SixRestriction as R
import OddJames as O
import SuspensionColumns as Columns
import SixColumns
import SixClassification
import SixJames
import SixFibre
open IsGroupHom

X = S₊∙ 5
A = π'Gr 15 X
E₅ = suspMapπ'Hom {A = X} 15

open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import UnstableClient using (nine-five; first-at-one)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (η)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.FourthStem using () renaming (q to hopf)
open import StableStems.TwoValues using (module Pair)
open import SuspensionComposition using (iterate)
open import EtaTop using (target; outside)
import EtaAdjointBoundary as Boundary
import BS3OctonionicProjection as Oct
import EleventhFifthKernel as Old
open S using (∣_∣₂)

-- The generator on S⁵ is the suspended quaternionic Hopf
-- projection followed by η and the octonionic Hopf projection.
private
  module Raise = Pre.With Oct.projection
  module High = Chart 239 _ (seventh-stem 2)
  module Low = Chart 1 _ nine-five
  post = π'∘∙Hom 7 hopf
  up = suspMapπ'Hom {A = S₊∙ 4} 7
  map₈ = hopf ∘∙ η 4
  b = suspMap 7 map₈
  abstract
    formula : ∣ b ∘∙ projection 0 ∣₂ ≡ target
    formula = cong ∣_∣₂ (sym (suspend-composite-at 7 14 map₈ Oct.projection)
      ∙ cong (suspMap 14) (∘∙-assoc hopf (η 4) Oct.projection))
    mark : fst (Raise.At.by X) Low.generator ≡ target
    mark = cong (fst (Raise.At.by X)) (cong (fst up)
      (cong (fst post) (first-at-one 4))) ∙ formula

    dies : isInKer E₅ target
    dies = cong (fst E₅) (sym formula) ∙ cong ∣_∣₂
        (suspend-composite-at 8 15 b (projection 0))
      ∙ cong (fst (Pre.With.At.by (projection 0) (S₊∙ 6)))
          (isContr→isProp (fourth-stem 0) ∣ suspMap 8 b ∣₂ (1π' 10))
      ∙ pres1 (snd (Pre.With.At.by (projection 0) (S₊∙ 6)))

  module Cases = Pair A target (Old.killed target dies)
  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    module D = SixFibre.On h (fst p)
    module F = D.F
    module G = D.G
    module P = SixColumns.On h (SixClassification.On.pulls h p)
    module Range (U : AbGroup ℓ-zero) where
      module C = Columns.For.On (S₊∙ 5) V
        (isConnectedSubtr 3 8 (isConnectedPath 11 (sphereConnected 11) _ _)) (fst h) U
      module I = C.Initial 8 (isConnectedσ 4 {A = S₊∙ 5} (sphereConnected 5))
        (isConnectedSubtr 10 1 (isConnectedPath 11 (sphereConnected 11) _ _))
      module N = R.On U
      module L = R.Domain.On U

      off : (n : ℕ) → isContr (N.H (5 + n)) → isContr (N.H n)
        → isContr (L.H (5 + n)) → isEquiv (C.column (5 + n))
      off n a b = C.vanishing (5 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O.On.sphere U 5 n)) b)

      abstract
        through : C.Below 18
        through = (((((((((I.through ,
          off 4 (N.away 0 8 0 refl) (N.away 0 3 5 refl) (L.away 1 3 0 refl)) , P.ten U) ,
          off 6 (N.away 1 0 8 refl) (N.away 0 5 3 refl) (L.away 2 0 3 refl)) ,
          off 7 (N.away 1 1 7 refl) (N.away 0 6 2 refl) (L.away 2 1 2 refl)) ,
          off 8 (N.away 1 2 6 refl) (N.away 0 7 1 refl) (L.away 2 2 1 refl)) ,
          off 9 (N.away 1 3 5 refl) (N.away 0 8 0 refl) (L.away 2 3 0 refl)) , P.fifteen U) ,
          off 11 (N.away 1 5 3 refl) (N.away 1 0 8 refl) (L.away 3 0 3 refl)) ,
          off 12 (N.away 1 6 2 refl) (N.away 1 1 7 refl) (L.away 3 1 2 refl)) ,
          off 13 (N.away 1 7 1 refl) (N.away 1 2 6 refl) (L.away 3 2 1 refl)

    private
      H = π'Gr 15 F.fib
      τ = fst (Adj.adj X 15)
      include = G.A→B 15
      project = F.fib→A 15
      d = F.B→fib 15

    abstract
      acyclic : All G.fib 16
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 16
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 17 (Range.C.embedding U 18 (Range.through U)))) (pt F.fib)

      low : isContr (π' 8 G.fib)
      low = detect 7 G.fib (isConnectedSubtr 3 6 D.second)
        (λ U → down U 8 (down U 9 (down U 10 (down U 11 (down U 12
          (down U 13 (down U 14 (down U 15 (acyclic U)))))))))

      high : isContr (π' 16 G.fib)
      high = detect 15 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      square : (x : fst A) → fst E₅ x ≡ Iso.fun τ (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (bot□ {A = X} 15 f)
        ∙ cong (Iso.fun τ) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
    module J = Boundary.On h
    abstract
      mono : {x y : fst A} → fst include x ≡ fst include y → x ≡ y
      mono = isInjective→isMono include λ x e → T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 15)) (isContr→isProp high v (1π' 16))
          ∙ pres1 (snd (G.fib→A 15)) }) (G.Ker-A→B⊂Im-fib→A 15 x e)

      bottom : isInIm (G.A→B 8) (fst (J.δ 8) ∣ idfun∙ (S₊∙ 11) ∣₂)
      bottom = G.Ker-B→fib⊂Im-A→B 7 _ (isContr→isProp low _ _)

      element : (x : fst A) → isInKer E₅ x → T.∥ Cases.Either x ∥₁
      element x e = T.rec2 T.squash₁ (λ { (v , r) (z , s) →
        let i = fst (invEq (fst (seventh-stem 2)) z)
            j = fst (invEq (fst nine-five) v)
        in T.∣ subst Cases.Either (mono
          (homPresℤ· include (pos j ℤ[ A ]· target) (pos i)
            ∙ cong (pos i ℤ[ H ]·_) (homPresℤ· include target (pos j)
              ∙ cong (pos j ℤ[ H ]·_) (cong (fst include) (sym mark) ∙ Raise.commute D.j Low.generator)
              ∙ sym (homPresℤ· (Raise.At.by F.fib) (fst (G.A→B 8) Low.generator) (pos j))
              ∙ cong (fst (Raise.At.by F.fib)) (sym (homPresℤ· (G.A→B 8) Low.generator (pos j))
                ∙ cong (fst (G.A→B 8)) (Low.generates v) ∙ r)
              ∙ sym (J.natural Oct.projection ∣ idfun∙ (S₊∙ 11) ∣₂)
              ∙ cong (fst (J.δ 15)) (cong ∣_∣₂ (∘∙-idʳ (projection 2)) ∙ sym (seventh-stem-at-one 2)))
            ∙ sym (homPresℤ· (J.δ 15) High.generator (pos i))
            ∙ cong (fst (J.δ 15)) (High.generates z) ∙ s))
            (Cases.scale i _ (Cases.times j)) ∣₁ }) bottom
        (J.exact 15 (fst include x)
          (isoFunInjective τ _ _ (sym (square x) ∙ e ∙ sym (pres1 (snd (Adj.up X 15))))))

abstract
  kernel : (x : fst A) → isInKer E₅ x → T.∥ (x ≡ 1π' 16) ⊎ (x ≡ target) ∥₁
  kernel x e = T.rec T.squash₁ (λ { (h , p) → On.element h p x e }) SixJames.extension

  killed : isInKer E₅ target
  killed = dies

  nonzero : ¬ (target ≡ 1π' 16)
  nonzero e = outside (1π' 14) (pres1 (snd (iterate 13 2 2)) ∙ sym e)

  reflect : (x : π' 14 (S₊∙ 3)) → isInKer (iterate 13 2 3) x → isInKer (iterate 13 2 2) x
  reflect x e = T.rec (S.squash₂ _ _) (Sum.rec (λ p → p) (λ p → Empty.rec (outside x p)))
    (kernel (fst (iterate 13 2 2) x) e)
