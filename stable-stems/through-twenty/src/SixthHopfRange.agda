{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthHopfRange where

-- The four columns immediately above twenty vanish. Consequently
-- S⁵ → fib(ΩS⁶ → ΩS¹¹) is still an equivalence through π₂₂
-- and is surjective in degree 23.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SixthRimProjection using (module L; module Column)
import SixthRimProjection as Rim
import SixRestriction as R
import SixFibre
import SixJames
import SixFourthFibre
import SixHopfParity
open IsGroupHom

X = π'Gr 19 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 5} 19
module T₂ = Column 20 using (B; E; w)
Cover = (x : fst T₂.B) → isInIm T₂.E (pos 56 ℤ[ T₂.B ]· x)

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixFourthFibre.On h p using (module D; module F; module G; module Range)
  private
    abstract
      full : All G.fib 22
      full U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 22
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 23 (Range.C.embedding U 24 ((((Range.through U ,
            Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
              (Range.Dom.away U 4 0 3 refl)) ,
            Range.off U 17 (Range.N.away U 2 1 7 refl) (Range.N.away U 1 6 2 refl)
              (Range.Dom.away U 4 1 2 refl)) ,
            Range.off U 18 (Range.N.away U 2 2 6 refl) (Range.N.away U 1 7 1 refl)
              (Range.Dom.away U 4 2 1 refl)) ,
            Range.off U 19 (Range.N.away U 2 3 5 refl) (Range.N.away U 1 8 0 refl)
              (Range.Dom.away U 4 3 0 refl))))) (pt F.fib)

      acyclic : All G.fib 20
      acyclic U = down U 20 (down U 21 (full U))

      low : isContr (π' 19 G.fib)
      low = detect 18 G.fib (isConnectedSubtr 3 6 D.second) (λ U → down U 19 (acyclic U))

      high : isContr (π' 20 G.fib)
      high = detect 19 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      twenty-one : isContr (π' 21 G.fib)
      twenty-one = detect 20 G.fib (isConnectedSubtr 3 6 D.second) (λ U → down U 21 (full U))

      twenty-two : isContr (π' 22 G.fib)
      twenty-two = detect 21 G.fib (isConnectedSubtr 3 6 D.second) full

  module Exact₂₁ = L.Degree h D.j (λ _ → refl) 20 (SixFibre.Along.inclusion D.j 19 high twenty-one)
  module Map₂₁ = L.With h D.j (λ _ → refl) 20
  module Exact₂₂ = L.Degree h D.j (λ _ → refl) 21 (SixFibre.Along.inclusion D.j 20 twenty-one twenty-two)
  module Map₂₂ = L.With h D.j (λ _ → refl) 21
  module Exact = L.Degree h D.j (λ _ → refl) 19 (SixFibre.Along.inclusion D.j 18 low high)
  module Map = L.With h D.j (λ _ → refl) 19
  twice = SixHopfParity.At.twice h p

  module Map₂₃ = L.With h D.j (λ _ → refl) 22 using (E; adj; project; square)

  abstract
    onto : isSurjective (G.A→B 22)
    onto x = G.Ker-B→fib⊂Im-A→B 21 x (isContr→isProp twenty-two _ _)

    exact₂₃ : (x : π' 24 (S₊∙ 6)) → isInKer (L.H h 22) x → isInIm Map₂₃.E x
    exact₂₃ x u = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (a , q) → a , Map₂₃.square a
      ∙ cong (Iso.fun Map₂₃.adj) (cong (fst Map₂₃.project) q ∙ t) ∙ Iso.sec Map₂₃.adj x }) (onto v) })
      (F.Ker-A→B⊂Im-fib→A 22 (Iso.inv Map₂₃.adj x)
        (sym (Iso.ret (fst (L.Target.adj 22)) _) ∙ cong (fst (L.Target.down 22)) u ∙ pres1 (snd (L.Target.down 22))))

  module Given (c : isContr (π' 12 (S₊∙ 7))) (cover : Cover) where
    module A = Rim.On h c twice 20
    private
      d = Exact.boundary
      abstract
        vanishes : (y : fst T₂.B) → isInKer d (pos 112 ℤ[ T₂.B ]· y)
        vanishes y = cong (fst d) (multiply T₂.B y 2 56) ∙ T.rec (S.squash₂ _ _)
          (λ { (v , t) → cong (fst d) (sym t) ∙ Exact.following (fst T₂.w v) })
          (A.image _ (cover y))

    abstract
      kernel : (x : fst X) → isInKer E x → pos 112 ℤ[ X ]· x ≡ 1π' 20
      kernel x t = T.rec (S.squash₂ _ _) (λ { (y , p) → cong (pos 112 ℤ[ X ]·_) (sym p)
        ∙ sym (homPresℤ· d y (pos 112)) ∙ vanishes y }) (Exact.previous x t)
