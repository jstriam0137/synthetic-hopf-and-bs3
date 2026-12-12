{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesTopDisk where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.James.Inductive.Base as I
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
import StemSeven.JamesBoundary as B
import StemSeven.JamesCover as E
private module K = E.K
import StemSeven.JamesReading as J
open import StemSeven.JamesTopSmash using (X; Quot; cell; wall)
open import StemSeven.JamesDimension using (Dimension; dim-sphere)

Q = Quot 2
end = I.incl (fst B.Two.C≃J₂ (pt J.stage))
disk-meridian : S₊ 11 → Path (typ Q) (pt Q) (cell 2 end)
disk-meridian s = wall 2 (fst B.Two.C≃J₂ (fst B.third-attaching s))
  ∙ cong (cell 2) (snd (fst E.pointed-cover s))

top : S₊ 12 → typ Q
top north = pt Q
top south = cell 2 end
top (merid s i) = disk-meridian s i

private
  module Stage = B.Stage
  term : Stage.𝕁 2 → Unit
  term _ = tt
  incl = I.incl {X∙ = X} {n = 2}
  con₂ : isConnectedFun 5 term
  con₂ = isConnectedFunCancel (I.incl {X∙ = X} {n = 1}) term 4
    (isConnectedFunSubtr 4 4 _ (Stage.isConnectedIncl 4 (sphereConnected 4) 1))
    (isConnected→isConnectedFun 5 (isConnectedRetractFromIso 5 (equivToIso Stage.𝕁₁≃X) (sphereConnected 4)))
  module BM = BlakersMassey□ term incl 4 11 con₂ (Stage.isConnectedIncl 4 (sphereConnected 4) 2)
  raw : typ K.LES.fib ≃ fiber incl end
  raw = Σ-cong-equiv-fst B.Two.C≃J₂
  input-iso : Iso (fiber incl end) (BM.fib× (tt , end))
  Iso.fun input-iso (u , r) = u , refl , r
  Iso.inv input-iso (u , p , r) = u , r
  Iso.sec input-iso (u , p , r) i = u , isProp→isSet isPropUnit _ _ refl p i , r
  Iso.ret input-iso _ = refl
  inputs = isoToEquiv input-iso
  action : BM.fib× (tt , end) → BM.PushoutGenPath× (tt , end)
  action = P.push
  unpack : Iso (BM.PushoutGenPath× (tt , end)) (Path (typ Q) (pt Q) (cell 2 end))
  unpack = congIso (invIso (P.IsoPushoutPushoutGen term incl))

disk-meridian-connected : isConnectedFun 12 disk-meridian
disk-meridian-connected = isConnectedComp _ _ _
  (isEquiv→isConnected _ (isoToIsEquiv unpack) 12)
  (isConnectedComp action _ _ (isConnectedFunSubtr 12 3 _ (BM.BM-f-g.Excision tt end))
    (isConnectedComp _ _ _ (isEquiv→isConnected _ (snd inputs) 12)
      (isConnectedComp (fst raw) (fst E.pointed-cover) _ (isEquiv→isConnected _ (snd raw) 12) E.pointed-cover-connected)))

private
  mere : {n : ℕ} {Z : Type₀} → isConnected (suc n) Z → PT.∥ Z ∥₁
  mere {n} c = Tr.rec PT.squash₁ PT.∣_∣₁
    (fst (isConnectedSubtr' n 1 c))

  raise : {n : ℕ} {A : Type₀} → Dimension n A → Dimension (suc n) (Susp A)
  raise {n} {A} dim F c = PT.rec2 PT.squash₁ select (mere (c north)) (mere (c south))
    where
    select : F north → F south → PT.∥ ((a : Susp A) → F a) ∥₁
    select x y = PT.map assemble (dim (λ a → PathP (λ i → F (merid a i)) x y)
      (λ a → isConnectedPathP (suc n) (c south) x y))
      where
      assemble : ((a : A) → PathP (λ i → F (merid a i)) x y) → (a : Susp A) → F a
      assemble h north = x
      assemble h south = y
      assemble h (merid a i) = h a i

  dim₁₁ = raise (raise (raise (raise (raise (raise (raise dim-sphere))))))
  q-connected = isConnectedCofib 11 (Stage.isConnectedIncl 4 (sphereConnected 4) 2)

-- The map exists for every twelve-sphere, even with arbitrary pole values.
top-covers-twelve : (f : S₊ 12 → typ Q) →
  PT.∥ Σ[ u ∈ (S₊ 11 → S₊ 11) ] (top ∘ suspFun u ≡ f) ∥₁
top-covers-twelve f = PT.rec2 PT.squash₁ poles
  (mere (isConnectedPath 12 q-connected (pt Q) (f north)))
  (mere (isConnectedPath 12 q-connected (cell 2 end) (f south)))
  where
  poles : pt Q ≡ f north → cell 2 end ≡ f south →
    PT.∥ Σ[ u ∈ (S₊ 11 → S₊ 11) ] (top ∘ suspFun u ≡ f) ∥₁
  poles n s = PT.map glue (dim₁₁ (λ a → fiber disk-meridian (longitude a))
    (λ a → disk-meridian-connected (longitude a)))
    where
    longitude : S₊ 11 → pt Q ≡ cell 2 end
    longitude a = n ∙∙ cong f (merid a) ∙∙ sym s
    glue : ((a : S₊ 11) → fiber disk-meridian (longitude a)) →
      Σ[ u ∈ (S₊ 11 → S₊ 11) ] (top ∘ suspFun u ≡ f)
    glue lifting = (fst ∘ lifting) , funExt hom
      where
      hom : (z : S₊ 12) → top (suspFun (fst ∘ lifting) z) ≡ f z
      hom north = n
      hom south = s
      hom (merid a i) j = (_◁_ {A = λ k → n k ≡ s k} (snd (lifting a))
        (λ k → doubleCompPath-filler n (cong f (merid a)) (sym s) (~ k))) j i
