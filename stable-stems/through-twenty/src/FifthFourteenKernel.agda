{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthFourteenKernel where

-- In degree 19 the fifth suspension still has kernel killed by two.
-- The extra James comparison column has zero source and target.
-- Every member of π₂₁S¹¹ is a double suspension, so twice it is
-- hit by precomposing the same bottom James lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.PrimaryAssembly using (small-five)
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
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import ThreeByThree using (Period)
import StemSeven.TorsionTransfer as TT
import TenthSuspensions as Ten
import SixFourthFibre

X = S₊∙ 5
A = π'Gr 18 X
E₅ = suspMapπ'Hom {A = X} 18

private
  Y = S₊∙ 10
  Z = Ω (S₊∙ 11)
  B = π'Gr 19 Z
  adj = Adj.adj Y 19
  bottom : π' 10 Z
  bottom = S.∣ toSuspPointed Y ∣₂
  double = Torsion.scale B (π'-comm 18 {A = Z}) 2
  twice = compGroupHom Ten.E₉ Ten.E₁₀

  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    open SixFourthFibre.On h p using (module D; module F; module G; module Range)
    private
      H = π'Gr 18 F.fib
      τ = fst (Adj.adj X 18)
      include = G.A→B 18
      project = F.fib→A 18
      d = F.B→fib 18
    abstract
      acyclic : All G.fib 19
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 19
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 20 (Range.C.embedding U 21 (Range.through U ,
            Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
              (Range.Dom.away U 4 0 3 refl))))) (pt F.fib)

      low : isContr (π' 8 G.fib)
      low = detect 7 G.fib (isConnectedSubtr 3 6 D.second)
        (λ U → down U 8 (down U 9 (down U 10 (down U 11 (down U 12
          (down U 13 (down U 14 (down U 15 (down U 16 (down U 17 (down U 18 (acyclic U))))))))))))

      high : isContr (π' 19 G.fib)
      high = detect 18 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      two : (x : π' 9 F.fib) → pos 2 ℤ[ π'Gr 8 F.fib ]· x ≡ 1π' 9
      two x = T.rec (S.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ π'Gr 8 F.fib ]·_) (sym q)
        ∙ sym (homPresℤ· (G.A→B 8) v (pos 2)) ∙ cong (fst (G.A→B 8)) (small-five v)
        ∙ pres1 (snd (G.A→B 8)) }) (G.Ker-B→fib⊂Im-A→B 7 x (isContr→isProp low _ _))

      previous : isInIm (F.A→B 9) (pos 2 ℤ[ π'Gr 9 Z ]· bottom)
      previous = F.Ker-B→fib⊂Im-A→B 8 _
        (homPresℤ· (F.B→fib 8) bottom (pos 2) ∙ two _)

      hit : (z : fst (Ten.A 9)) → isInIm (F.A→B 19)
        (fst double (Iso.inv (fst adj) (fst twice z)))
      hit = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
        let module Raise = Pre.With f in
        T.map (λ { (v , q) → fst (Raise.At.by (Ω (S₊∙ 6))) v ,
          Raise.commute h v ∙ cong (fst (Raise.At.by Z)) q
          ∙ homPresℤ· (Raise.At.by Z) bottom (pos 2)
          ∙ cong (fst double) (sym (cong (Iso.inv (fst adj)) (cong S.∣_∣₂
            (bot□ {A = Y} 19 (suspMap 18 f))) ∙ Iso.ret (fst adj) (fst (Raise.At.by Z) bottom))) }) previous

      boundary : (x : fst B) → isInKer d (fst double x)
      boundary x = F.Im-A→B⊂Ker-B→fib 18 _
        (T.rec T.squash₁ (λ { (z , p) → subst (isInIm (F.A→B 19))
          (cong (fst double) (cong (Iso.inv (fst adj)) p ∙ Iso.ret (fst adj) x)) (hit z) })
          (compSurjective Ten.E₉ Ten.E₁₀ Ten.onto-nine Ten.onto-ten (Iso.fun (fst adj) x)))

      square : (x : fst A) → fst E₅ x ≡ Iso.fun τ (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (bot□ {A = X} 18 f)
        ∙ cong (Iso.fun τ) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      killed : (x : fst A) → isInKer E₅ x → pos 2 ℤ[ A ]· x ≡ 1π' 19
      killed x q = T.rec (S.squash₂ _ _) (λ { (v , w) → sym w
        ∙ cong (fst (G.fib→A 18)) (isContr→isProp high v _) ∙ pres1 (snd (G.fib→A 18)) })
        (G.Ker-A→B⊂Im-fib→A 18 _ (homPresℤ· include x (pos 2)
          ∙ T.rec (S.squash₂ _ _) (λ { (u , e) → cong (pos 2 ℤ[ H ]·_) (sym e)
            ∙ sym (homPresℤ· d u (pos 2)) ∙ boundary u })
            (F.Ker-fib→A⊂Im-B→fib 18 (fst include x)
              (sym (Iso.ret τ _) ∙ cong (Iso.inv τ) (sym (square x) ∙ q)
                ∙ pres1 (snd (Adj.down X 18))))))

abstract
  killed : (x : fst A) → isInKer E₅ x → pos 2 ℤ[ A ]· x ≡ 1π' 19
  killed x q = T.rec (S.squash₂ _ _) (λ { (h , p) → On.killed h p x q }) SixJames.extension

  injective : (x : fst A) → Period 3 A x → isInKer E₅ x → x ≡ 1π' 19
  injective x p q = sym (snd (TT.two 1) A x p)
    ∙ cong (pos 2 ℤ[ A ]·_) (killed x q) ∙ rUnitℤ· A (pos 2)
