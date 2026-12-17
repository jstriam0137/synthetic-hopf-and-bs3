{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhFifthKernel where

-- The James map to ΩS¹¹ hits twice the bottom class since π₉(S⁵)
-- has period two. Precomposition by σ₁₀ therefore hits twice the
-- generator in degree seventeen. The remaining fibre has trivial
-- π₁₆ by the integral column comparison.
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

private
  module Raise = Pre.With (projection 0)
  Y = S₊∙ 10
  Z = Ω (S₊∙ 11)
  B = π'Gr 16 Z
  adj = Adj.adj Y 16
  chart = compGroupEquiv (seventh-stem 2) (GroupIso→GroupEquiv (invGroupIso adj))
  module Target = Chart 239 B chart
  bottom : π' 10 Z
  bottom = S.∣ toSuspPointed Y ∣₂
  double = Torsion.scale B (π'-comm 15 {A = Z}) 2

  abstract
    generator : Target.generator ≡ fst (Raise.At.by Z) bottom
    generator = cong (Iso.inv (fst adj))
      (seventh-stem-at-one 2 ∙ cong S.∣_∣₂ (bot□ {A = Y} 16 (projection 1))) ∙ Iso.ret (fst adj) _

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

      two : (x : π' 9 F.fib) → pos 2 ℤ[ π'Gr 8 F.fib ]· x ≡ 1π' 9
      two x = T.rec (S.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ π'Gr 8 F.fib ]·_) (sym q)
        ∙ sym (homPresℤ· (G.A→B 8) v (pos 2)) ∙ cong (fst (G.A→B 8)) (small-five v)
        ∙ pres1 (snd (G.A→B 8)) }) (G.Ker-B→fib⊂Im-A→B 7 x (isContr→isProp low _ _))

      previous : isInIm (F.A→B 9) (pos 2 ℤ[ π'Gr 9 Z ]· bottom)
      previous = F.Ker-B→fib⊂Im-A→B 8 _
        (homPresℤ· (F.B→fib 8) bottom (pos 2) ∙ two _)

      hit : isInIm (F.A→B 16) (fst double Target.generator)
      hit = T.map (λ { (v , q) → fst (Raise.At.by (Ω (S₊∙ 6))) v ,
        Raise.commute h v ∙ cong (fst (Raise.At.by Z)) q
          ∙ homPresℤ· (Raise.At.by Z) bottom (pos 2) ∙ cong (fst double) (sym generator) }) previous

      boundary : (x : fst B) → isInKer d (fst double x)
      boundary x = let i = pos (fst (invEq (fst chart) x)) in
        T.rec (S.squash₂ _ _) (λ { (v , q) →
          F.Im-A→B⊂Ker-B→fib 15 _ T.∣ (i ℤ[ π'Gr 16 (Ω (S₊∙ 6)) ]· v) ,
            homPresℤ· (F.A→B 16) _ i ∙ cong (i ℤ[ B ]·_) q
              ∙ sym (homPresℤ· double Target.generator i) ∙ cong (fst double) (Target.generates x) ∣₁ }) hit

      square : (x : fst A) → fst E₅ x ≡ Iso.fun τ (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (bot□ {A = X} 15 f)
        ∙ cong (Iso.fun τ) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      killed : (x : fst A) → isInKer E₅ x → pos 2 ℤ[ A ]· x ≡ 1π' 16
      killed x q = T.rec (S.squash₂ _ _) (λ { (v , w) → sym w
        ∙ cong (fst (G.fib→A 15)) (isContr→isProp high v _) ∙ pres1 (snd (G.fib→A 15)) })
        (G.Ker-A→B⊂Im-fib→A 15 _ (homPresℤ· include x (pos 2)
          ∙ T.rec (S.squash₂ _ _) (λ { (u , e) → cong (pos 2 ℤ[ H ]·_) (sym e)
            ∙ sym (homPresℤ· d u (pos 2)) ∙ boundary u })
            (F.Ker-fib→A⊂Im-B→fib 15 (fst include x)
              (sym (Iso.ret τ _) ∙ cong (Iso.inv τ) (sym (square x) ∙ q)
                ∙ pres1 (snd (Adj.down X 15))))))

abstract
  killed : (x : fst A) → isInKer E₅ x → pos 2 ℤ[ A ]· x ≡ 1π' 16
  killed x q = T.rec (S.squash₂ _ _) (λ { (h , p) → On.killed h p x q }) SixJames.extension
